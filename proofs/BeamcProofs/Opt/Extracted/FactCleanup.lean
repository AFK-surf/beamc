import BeamcProofs.Opt.Extracted.FactRefineReads
import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution

namespace BeamcProofs.Opt.Extracted.FactCleanup

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcCore.Opt.FactsCheckProofs
open FactReadScope (Reads weaker_read)
open FactValidation (ExecutableDefinition WeakenedValues)
open FactOperands (args_uses arm_args_used)
open BeamcProofs.Opt.FullPassSound.Gvn (vector_index_fits)

private theorem leq_weaker {point old new : VF}
    (weak : new = old ∨ new = .Any) (checked : FactsProofs.leqP point old = true) :
    FactsProofs.leqP point new = true := by
  rcases weak with rfl | rfl
  · exact checked
  · exact Result.ok_injective ((FactsProofs.leq_eq _ _).symm.trans (FactsProofs.leq_any _))

private theorem vals_at {facts : opt.facts.Facts} {i : Nat} {row : alloc.vec.Vec VF}
    (found : facts.vals.val[i]? = some row) : valsOf facts i = row.val := by
  simp [valsOf, found]

private theorem params_after {p : ssa.SsaProgram} {callee : Nat} {args : List ssa.ValId}
    {a b : List VF} {before after : opt.facts.Facts}
    (weak : WeakenedValues before after)
    (same : ∀ arg ∈ args, getP b arg = getP a arg)
    (checked : ParamsOK p callee args a before) : ParamsOK p callee args b after := by
  obtain ⟨g, blk, calleeAt, entryAt, size, parameters⟩ := checked
  refine ⟨g, blk, calleeAt, entryAt, size, fun k hk hp => ?_⟩
  obtain ⟨inside, prior⟩ := parameters k hk hp
  have stored : callee < after.vals.val.length := weak.1.symm ▸ inside
  refine ⟨stored, ?_⟩
  rw [same _ (List.getElem_mem hk)]
  apply leq_weaker _ prior
  have beforeAt := vals_at (List.getElem?_eq_getElem (l := before.vals.val) inside)
  have afterAt := vals_at (List.getElem?_eq_getElem (l := after.vals.val) stored)
  simpa only [beforeAt, afterAt] using weaker_read weak callee blk.params.val[k]

private theorem instruction_after {p : ssa.SsaProgram} {fi : Nat} {ins : ssa.SsaInstr}
    {before after : opt.facts.Facts} {uses : alloc.vec.Vec ssa.ValId}
    (accepted : after.accepted = before.accepted) (rets : after.rets = before.rets)
    (weak : WeakenedValues before after)
    (collected : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (same : ∀ v ∈ uses.val, getP (valsOf after fi) v = getP (valsOf before fi) v)
    (checked : InstrOK p fi ins before) : InstrOK p fi ins after := by
  obtain ⟨f, vals, out, ds, found, oldRow, transferred, defs, dests, call⟩ := checked
  have old := vals_at oldRow
  have inside : fi < after.vals.val.length := weak.1.symm ▸ (List.getElem?_eq_some_iff.mp oldRow).1
  have newRow := List.getElem?_eq_getElem (l := after.vals.val) inside
  have row := vals_at newRow
  refine ⟨f, _, out, ds, found, newRow, ?_, defs, ?_, ?_⟩
  · rw [rets, FactReadCongr.transfer_reads (b := vals.deref) collected
      (by simpa only [deref_val, old, row] using same)]
    exact transferred
  · intro marked k hk
    rw [accepted] at marked
    apply leq_weaker _ (dests marked k hk)
    simpa only [row, old] using weaker_read weak fi ds.val[k]
  · intro dsts callee args exc direct inRange marked
    rw [accepted] at marked
    refine params_after weak (fun v used => ?_) (call dsts callee args exc direct inRange marked)
    have shape : uses.val = args.val := args_uses (by simpa only [direct, opt.ir.instr_uses] using collected)
    simpa only [row, old] using same v (shape.symm ▸ used)

private theorem term_after {p : ssa.SsaProgram} {fi : Nat} {term : ssa.SsaTerm}
    {before after : opt.facts.Facts} {uses : alloc.vec.Vec ssa.ValId}
    (accepted : after.accepted = before.accepted) (rets : after.rets = before.rets)
    (weak : WeakenedValues before after)
    (collected : opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (same : ∀ v ∈ uses.val, getP (valsOf after fi) v = getP (valsOf before fi) v)
    (checked : TermOK p fi term before) : TermOK p fi term after := by
  cases term <;> simp only [TermOK] at checked ⊢
  all_goals try solve | simpa only [retsOf, rets] using checked
  case Return vs =>
    intro k hk hr
    have shape := args_uses collected
    rw [same _ (shape.symm ▸ List.getElem_mem hk)]
    simp only [retsOf, rets] at checked hr ⊢
    exact checked k hk hr
  case TailCallDirect callee args =>
    intro inside
    obtain ⟨params, returned⟩ := checked inside
    refine ⟨fun marked => params_after weak ?_ (params (accepted ▸ marked)), ?_⟩
    · have shape := args_uses collected
      exact fun v member => same v (shape.symm ▸ member)
    · simpa only [retsOf, rets] using returned

private theorem edges_after {f : ssa.SsaFunction} {fi : Nat} {term : ssa.SsaTerm}
    {before after : opt.facts.Facts} {defs : Slice opt.cfg.DefSite} {uses : alloc.vec.Vec ssa.ValId}
    {a b : alloc.vec.Vec VF}
    (old : before.vals.val[fi]? = some a) (new : after.vals.val[fi]? = some b)
    (weak : WeakenedValues before after)
    (collected : opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok uses)
    (termReads : ∀ v ∈ uses.val, ExecutableDefinition before fi defs v.val)
    (scope : Reads f defs before fi)
    (kept : ∀ v : ssa.ValId, ExecutableDefinition before fi defs v.val →
      getP (valsOf after fi) v = getP (valsOf before fi) v)
    (checked : EdgesOK f defs a.deref term) : EdgesOK f defs b.deref term := by
  have oldVals := vals_at old
  have newVals := vals_at new
  have same : ∀ v : ssa.ValId, ExecutableDefinition before fi defs v.val → getP b.deref.val v = getP a.deref.val v :=
    by simpa only [deref_val, oldVals, newVals] using kept
  obtain ⟨arms, listed, checked⟩ := checked
  refine ⟨arms, listed, fun k hk => ?_⟩
  obtain ⟨edge, refined, passed⟩ := checked k hk
  refine ⟨edge, FactRefineReads.refine_arm_reads collected termReads scope same refined, fun feasible => ?_⟩
  obtain ⟨target, found, lengthEq, params⟩ := passed feasible
  refine ⟨target, found, lengthEq, fun j hj hp => ?_⟩
  obtain ⟨arg, computed, below⟩ := params j hj hp
  have operand := arm_args_used collected (List.getElem_mem hj)
  have argRead := same _ (termReads _ operand)
  refine ⟨arg, ?_, ?_⟩
  · simpa only [argFact, opt.facts.edge_arg_fact, get_eq, argRead, bind_ok] using computed
  · apply leq_weaker _ below
    simpa only [deref_val, newVals, oldVals] using weaker_read weak fi target.params.val[j]

theorem block_after {p : ssa.SsaProgram} {fi : Nat} {f : ssa.SsaFunction}
    {before after : opt.facts.Facts} {defs : Slice opt.cfg.DefSite} {b : Usize} {blk : ssa.SsaBlock}
    (accepted : after.accepted = before.accepted) (rets : after.rets = before.rets)
    (weak : WeakenedValues before after) (scope : Reads f defs before fi)
    (kept : ∀ v : ssa.ValId, ExecutableDefinition before fi defs v.val →
      getP (valsOf after fi) v = getP (valsOf before fi) v)
    (found : p.functions.val[fi]? = some f)
    (inBlock : f.blocks.val[b.val]? = some blk) (executable : Exec before fi b.val)
    (checked : BlockOK p fi blk defs before) : BlockOK p fi blk defs after := by
  obtain ⟨uses, collected, termReads⟩ := scope.terminator b blk inBlock executable
  refine ⟨?_, ?_, term_after accepted rets weak collected (fun v member => kept v (termReads v member)) checked.2.2⟩
  · intro i inside
    let j : Usize := UScalar.ofNatCore i (vector_index_fits inside)
    have value : j.val = i := UScalar.ofNatCore_val_eq ..
    have atSlot : blk.instrs.val[j.val]? = some blk.instrs.val[i] := by
      rw [value, List.getElem?_eq_getElem inside]
    obtain ⟨operands, collected, reads⟩ := scope.instruction b blk inBlock executable j _ atSlot
    exact instruction_after accepted rets weak collected
      (fun v member => kept v (reads v member)) (checked.1 i inside)
  · intro marked
    rw [accepted] at marked
    obtain ⟨actual, old, stored, oldRow, checkedEdges⟩ := checked.2.1 marked
    cases Option.some.inj (stored.symm.trans found)
    have inside : fi < after.vals.val.length := weak.1.symm ▸ (List.getElem?_eq_some_iff.mp oldRow).1
    have newRow := List.getElem?_eq_getElem (l := after.vals.val) inside
    exact ⟨f, _, found, newRow,
      edges_after oldRow newRow weak collected termReads scope kept checkedEdges⟩

theorem rejected_calls_after {p : ssa.SsaProgram} {fi : Nat} {blk : ssa.SsaBlock}
    {before after : opt.facts.Facts} (accepted : after.accepted = before.accepted)
    (weak : WeakenedValues before after) (defaults : FactDefaults.DefaultValues before)
    (rejected : bmem before.accepted fi = false) (checked : CallsOK p fi blk before) :
    CallsOK p fi blk after := by
  have reads := FactReadScope.rejected_reads defaults weak rejected
  refine ⟨fun i ins dsts callee args exc call inside marked => ?_,
    fun callee args tail inside marked => ?_⟩
  · exact params_after weak (fun v _ => reads v)
      (checked.1 i ins dsts callee args exc call inside (accepted ▸ marked))
  · exact params_after weak (fun v _ => reads v) (checked.2 callee args tail inside (accepted ▸ marked))

end BeamcProofs.Opt.Extracted.FactCleanup
