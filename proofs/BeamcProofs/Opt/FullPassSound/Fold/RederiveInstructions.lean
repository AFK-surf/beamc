import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FullPassSound.Fold.Instructions

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

abbrev TransferOutputs := alloc.vec.Vec witness.ValFact
abbrev TransferDestinations := alloc.vec.Vec ssa.ValId
abbrev RederiveCursor := opt.facts.Facts × TransferOutputs × TransferDestinations × Usize

/-- A step of the actual instruction loop, including writes to the
fact table and the production cursor increment. -/
def rederiveInstructionStep (fi : Usize) (f : ssa.SsaFunction)
    (lits : alloc.vec.Vec ssa.LitNode) (instructions : alloc.vec.Vec ssa.SsaInstr)
    (before after : RederiveCursor) : Prop :=
  opt.fold.rederive_loop0_loop1.body lits fi f.id f.mod_atom f.fun_atom f.arity
    f.conv f.param_types f.ret_types f.blocks f.val_types instructions
    before.1 before.2.1 before.2.2.1 before.2.2.2 = ok (.cont after)

private theorem reset_vector {α : Type} (clone : core.clone.Clone α)
    (seed : α) (copies : clone.clone seed = ok seed) {prior cleared : alloc.vec.Vec α}
    (run : alloc.vec.Vec.resize clone prior 0#usize seed = ok cleared) :
    cleared = alloc.vec.Vec.new α := by
  have spec := alloc.vec.Vec.resize_spec clone prior 0#usize seed copies
  rw [run] at spec
  have contents := (WP.spec_ok cleared).mp spec
  have values : cleared.val = [] := by simpa [List.resize] using contents
  cases cleared with
  | mk slice =>
    have same : slice = (alloc.vec.Vec.new α).slice :=
      Slice.ext _ _ values
    cases same
    rfl

/-- The local instruction transfer must account for a definition when its
fall-through write actually occurs. The temporary vectors begin empty. -/
def InstructionTransfer (realized : Nat → Nat → Spec.FullVal → Prop) (fi : Usize)
    (f : ssa.SsaFunction) (lits : alloc.vec.Vec ssa.LitNode)
    (instructions : alloc.vec.Vec ssa.SsaInstr) (start : RederiveCursor)
    (returns : FactRows) : Prop :=
  ∀ {cursor : RederiveCursor} {instruction : ssa.SsaInstr}
    {row : TransferOutputs} {out : TransferOutputs} {destinations : TransferDestinations},
    Relation.ReflTransGen (rederiveInstructionStep fi f lits instructions) start cursor →
    ValueFacts realized cursor.1.vals →
    cursor.1.rets = returns →
    instructions.val[cursor.2.2.2.val]? = some instruction →
    cursor.1.vals.val[fi.val]? = some row →
    opt.facts.transfer f lits.deref instruction row.deref cursor.1.rets.deref
      (alloc.vec.Vec.new witness.ValFact) = ok out →
    opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok destinations →
    TransferFacts realized fi destinations out

/-- Every production instruction visit has one recorded transfer and one
merge into its source destination slots. -/
theorem rederiveInstructionStep.transfer {fi : Usize} {f : ssa.SsaFunction}
    {lits : alloc.vec.Vec ssa.LitNode} {instructions : alloc.vec.Vec ssa.SsaInstr}
    {before after : RederiveCursor}
    (step : rederiveInstructionStep fi f lits instructions before after) :
    ∃ (instruction : ssa.SsaInstr) (row : TransferOutputs),
      instructions.val[before.2.2.2.val]? = some instruction ∧ before.1.vals.val[fi.val]? = some row ∧
      opt.facts.transfer f lits.deref instruction row.deref before.1.rets.deref
        (alloc.vec.Vec.new witness.ValFact) = ok after.2.1 ∧
      opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok after.2.2.1 ∧
      opt.fold.rederive_loop0_loop1_loop0 fi before.1.vals after.2.1 after.2.2.1 0#usize = ok after.1.vals ∧
      after.1.rets = before.1.rets ∧ after.1.exec = before.1.exec ∧ after.1.accepted = before.1.accepted := by
  obtain ⟨before, out, definitions, i⟩ := before
  obtain ⟨after, out', definitions', i'⟩ := after
  have run := step
  unfold rederiveInstructionStep at run
  simp only [opt.fold.rederive_loop0_loop1.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  rw [bind_eq_ok] at run
  obtain ⟨clearOut, emptyOut, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨clearDefs, emptyDefs, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨instruction, read, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨row, readFacts, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨learned, transfer, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨destinations, defines, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨merged, updates, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨next, _, run⟩ := run
  have noOutputs := reset_vector witness.ValFact.Insts.CoreCloneClone _ rfl emptyOut
  have noDestinations := reset_vector ssa.ValId.Insts.CoreCloneClone _ rfl emptyDefs
  subst clearOut
  subst clearDefs
  have fields : ssa.SsaFunction.mk f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
    f.ret_types f.blocks f.val_types = f := by cases f; rfl
  rw [fields] at transfer
  cases Result.ok_injective run
  exact ⟨instruction, row, vector_index.mp read, vector_index.mp readFacts,
    transfer, defines, updates, rfl, rfl, rfl⟩

private theorem instruction_advance {realized : Nat → Nat → Spec.FullVal → Prop}
    {fi : Usize} {f : ssa.SsaFunction} {lits : alloc.vec.Vec ssa.LitNode}
    {instructions : alloc.vec.Vec ssa.SsaInstr} {before after : opt.facts.Facts}
    {out out' : TransferOutputs} {definitions definitions' : TransferDestinations}
    {i i' : Usize} {start : RederiveCursor} {returns : FactRows}
    (valid : InstructionTransfer realized fi f lits instructions start returns)
    (visited : Relation.ReflTransGen (rederiveInstructionStep fi f lits instructions) start
      (before, out, definitions, i))
    (sound : ValueFacts realized before.vals) (returnTable : before.rets = returns)
    (run : rederiveInstructionStep fi f lits instructions (before, out, definitions, i)
      (after, out', definitions', i')) :
    ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted := by
  obtain ⟨_, _, found, stored, transfer, defines, updates, rets, exec, accepted⟩ := run.transfer
  have writes : TransferFacts realized fi definitions' out' :=
    valid visited sound returnTable found stored transfer defines
  exact ⟨merge_instruction_facts sound writes updates, rets, exec, accepted⟩

/-- Follow an additional table invariant through the actual instruction
visits alongside `ValueFacts`. -/
theorem rederive_instructions_keep {realized : Nat → Nat → Spec.FullVal → Prop} {invariant : opt.facts.Facts → Prop}
    {fi : Usize} {f : ssa.SsaFunction} {lits : alloc.vec.Vec ssa.LitNode}
    {instructions : alloc.vec.Vec ssa.SsaInstr} {before after : opt.facts.Facts}
    {out out' : TransferOutputs} {definitions definitions' : TransferDestinations} {i : Usize}
    {returns : FactRows}
    (valid : InstructionTransfer realized fi f lits instructions (before, out, definitions, i) returns)
    (sound : ValueFacts realized before.vals) (returnTable : before.rets = returns)
    (initialInvariant : invariant before)
    (preserve : ∀ {a b}, rederiveInstructionStep fi f lits instructions a b →
      ValueFacts realized a.1.vals → invariant a.1 → invariant b.1)
    (run : opt.fold.rederive_loop0_loop1 lits fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types out definitions instructions i =
      ok (after, out', definitions')) :
    (ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted) ∧
    invariant after ∧ ∃ cursor, instructions.val.length ≤ cursor.val ∧
      Relation.ReflTransGen (rederiveInstructionStep fi f lits instructions) (before, out, definitions, i)
        (after, out', definitions', cursor) := by
  unfold opt.fold.rederive_loop0_loop1 at run
  let preserved (facts : opt.facts.Facts) :=
    ValueFacts realized facts.vals ∧ facts.rets = before.rets ∧
      facts.exec = before.exec ∧ facts.accepted = before.accepted
  refine Extracted.loop_partial _ (fun state => preserved state.1 ∧ invariant state.1 ∧
    Relation.ReflTransGen (rederiveInstructionStep fi f lits instructions) (before, out, definitions, i) state)
    (fun result => preserved result.1 ∧ invariant result.1 ∧ ∃ cursor, instructions.val.length ≤ cursor.val ∧
      Relation.ReflTransGen (rederiveInstructionStep fi f lits instructions) (before, out, definitions, i)
        (result.1, result.2.1, result.2.2, cursor)) ?_ _
    ⟨⟨sound, rfl, rfl, rfl⟩, initialInvariant, .refl⟩ _ run
  rintro ⟨current, facts, defs, index⟩ ⟨⟨known, rets, exec, accepted⟩, currentInvariant, visited⟩
  constructor
  · rintro ⟨next, newFacts, newDefs⟩ done
    change opt.fold.rederive_loop0_loop1.body lits fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types instructions current facts defs index =
      ok (.done (next, newFacts, newDefs)) at done
    simp only [opt.fold.rederive_loop0_loop1.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i atEnd
      change ¬ index.val < instructions.val.length at atEnd
      cases Result.ok_injective done
      exact ⟨⟨known, rets, exec, accepted⟩, currentInvariant, index, Nat.le_of_not_gt atEnd, visited⟩
  · rintro ⟨next, newFacts, newDefs, nextIndex⟩ step
    have actual : opt.fold.rederive_loop0_loop1.body lits fi f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types instructions current facts defs index =
      ok (.cont (next, newFacts, newDefs, nextIndex)) := step
    obtain ⟨currentFacts, currentRets, currentExec, currentAccepted⟩ :=
      instruction_advance valid visited known (rets.trans returnTable) actual
    exact ⟨⟨currentFacts, currentRets.trans rets, currentExec.trans exec, currentAccepted.trans accepted⟩,
      preserve (a := (current, facts, defs, index)) step known currentInvariant, visited.tail actual⟩

/-- The actual instruction loop preserves valid value facts and records the
table at every cursor, up to the final state returned by the loop. -/
theorem rederive_instructions_with_history {realized : Nat → Nat → Spec.FullVal → Prop}
    {fi : Usize} {f : ssa.SsaFunction} {lits : alloc.vec.Vec ssa.LitNode}
    {instructions : alloc.vec.Vec ssa.SsaInstr} {before after : opt.facts.Facts}
    {out out' : TransferOutputs} {definitions definitions' : TransferDestinations} {i : Usize}
    {returns : FactRows}
    (valid : InstructionTransfer realized fi f lits instructions (before, out, definitions, i) returns)
    (sound : ValueFacts realized before.vals) (returnTable : before.rets = returns)
    (run : opt.fold.rederive_loop0_loop1 lits fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types out definitions instructions i =
      ok (after, out', definitions')) :
    (ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted) ∧
    ∃ cursor, instructions.val.length ≤ cursor.val ∧
      Relation.ReflTransGen (rederiveInstructionStep fi f lits instructions) (before, out, definitions, i)
        (after, out', definitions', cursor) := by
  obtain ⟨preserved, _, visited⟩ := rederive_instructions_keep (invariant := fun _ => True)
    valid sound returnTable trivial (fun _ _ _ => trivial) run
  exact ⟨preserved, visited⟩

/-- The actual instruction loop preserves valid value facts and leaves the
return table, executable bitmap and acceptance bits untouched. -/
theorem rederive_instructions {realized : Nat → Nat → Spec.FullVal → Prop}
    {fi : Usize} {f : ssa.SsaFunction} {lits : alloc.vec.Vec ssa.LitNode}
    {instructions : alloc.vec.Vec ssa.SsaInstr} {before after : opt.facts.Facts}
    {out out' : TransferOutputs} {definitions definitions' : TransferDestinations} {i : Usize}
    {returns : FactRows}
    (valid : InstructionTransfer realized fi f lits instructions (before, out, definitions, i) returns)
    (sound : ValueFacts realized before.vals) (returnTable : before.rets = returns)
    (run : opt.fold.rederive_loop0_loop1 lits fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types out definitions instructions i =
      ok (after, out', definitions')) :
    ValueFacts realized after.vals ∧ after.rets = before.rets ∧
      after.exec = before.exec ∧ after.accepted = before.accepted :=
  (rederive_instructions_with_history valid sound returnTable run).1

/-- The extracted duplicate for the entry block runs the very same body. -/
theorem rederive_entry_loop (lits : alloc.vec.Vec ssa.LitNode) (fi : Usize)
    (before : opt.facts.Facts) (f : ssa.SsaFunction) (out : TransferOutputs)
    (definitions : TransferDestinations) (block : ssa.SsaBlock) (index : Usize) :
    opt.fold.rederive_loop0_loop2 lits fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types out definitions block index =
    opt.fold.rederive_loop0_loop1 lits fi before f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types out definitions block.instrs index := rfl

end BeamcProofs.Opt.FullPassSound.Fold
