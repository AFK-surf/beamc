import BeamcProofs.Opt.Extracted.FactValidation

namespace BeamcProofs.Opt.Extracted.FactDependencies

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs
open BeamcCore.Opt.InterfProofs (bmem spec_iff_ok)
open BeamcProofs.Ssa (cast_usize)

structure RowsAgree (before after : opt.facts.Facts) (fi : Nat) : Prop where
  vals : before.vals.val[fi]? = after.vals.val[fi]?
  rets : before.rets.val[fi]? = after.rets.val[fi]?
  exec : before.exec.val[fi]? = after.exec.val[fi]?
  accepted : bmem before.accepted fi = bmem after.accepted fi

theorem RowsAgree.valsOf {before after : opt.facts.Facts} {fi : Nat}
    (same : RowsAgree before after fi) : valsOf before fi = valsOf after fi := by
  simp only [FactsCheckProofs.valsOf, same.vals]

theorem RowsAgree.retsOf {before after : opt.facts.Facts} {fi : Nat}
    (same : RowsAgree before after fi) : retsOf before fi = retsOf after fi := by
  simp only [FactsCheckProofs.retsOf, same.rets]

theorem RowsAgree.execOf {before after : opt.facts.Facts} {fi b : Nat}
    (same : RowsAgree before after fi) : Exec before fi b ↔ Exec after fi b := by
  simp only [Exec, same.exec]

private theorem return_row {rets : Slice (alloc.vec.Vec VF)} {c k : Usize}
    {out : alloc.vec.Vec VF} :
    (if c < Slice.len rets then do
      let row ← Slice.index_usize rets c
      if k < alloc.vec.Vec.len row then
        let fact ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice VF) row k
        alloc.vec.Vec.push out fact
      else alloc.vec.Vec.push out .Any
    else alloc.vec.Vec.push out .Any) =
      (match rets.val[c.val]? with
      | some row => if k < alloc.vec.Vec.len row then do
          let fact ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice VF) row k
          alloc.vec.Vec.push out fact
        else alloc.vec.Vec.push out .Any
      | none => alloc.vec.Vec.push out .Any) := by
  by_cases inside : c.val < rets.val.length
  · have bound : c < Slice.len rets := by simpa using inside
    obtain ⟨read, ran, value⟩ := (spec_iff_ok _ _).1 (Slice.index_usize_spec rets c bound)
    rw [List.getElem?_eq_getElem inside, ← value]
    simp only [bound, ite_true, ran, bind_ok]
  · have outside : ¬ c < Slice.len rets := by simpa using inside
    simp only [outside, ite_false, List.getElem?_eq_none (Nat.le_of_not_gt inside)]

theorem transfer_rets_read {f : ssa.SsaFunction} {literals : Slice ssa.LitNode}
    {instr : ssa.SsaInstr} {vals : Slice VF} {before after : Slice (alloc.vec.Vec VF)}
    {out : alloc.vec.Vec VF}
    (same : ∀ dsts callee args exc, instr = .CallDirect dsts callee args exc →
      before.val[callee.val]? = after.val[callee.val]?) :
    opt.facts.transfer f literals instr vals before out =
      opt.facts.transfer f literals instr vals after out := by
  cases instr <;> try rfl
  case CallDirect dsts callee args exc =>
    have row := same dsts callee args exc rfl
    simp only [opt.facts.transfer, lift, bind_ok, opt.facts.transfer_loop0]
    congr 1
    funext state
    rcases state with ⟨current, i⟩
    simp only [opt.facts.transfer_loop0.body, return_row, cast_usize, row]

/-- To transport the call-argument test it suffices to preserve the facts
read at argument positions and at the callee's entry parameters. -/
theorem params_reads {p : ssa.SsaProgram} {callee : Nat} {args : List ssa.ValId}
    {before after : opt.facts.Facts} {vals nextVals : List VF}
    (rowExists : callee < before.vals.val.length → callee < after.vals.val.length)
    (argReads : ∀ arg ∈ args, getP vals arg = getP nextVals arg)
    (paramReads : ∀ g blk, p.functions.val[callee]? = some g → g.blocks.val[0]? = some blk →
      ∀ param ∈ blk.params.val,
        getP (valsOf before callee) param = getP (valsOf after callee) param)
    (valid : ParamsOK p callee args vals before) : ParamsOK p callee args nextVals after := by
  obtain ⟨g, blk, found, entry, arity, claims⟩ := valid
  refine ⟨g, blk, found, entry, arity, fun k inside slot => ?_⟩
  obtain ⟨old, checked⟩ := claims k inside slot
  have new := rowExists old
  refine ⟨new, ?_⟩
  have oldRow : (before.vals.val[callee]).val = valsOf before callee := by
    simp [valsOf, List.getElem?_eq_getElem old]
  have newRow : (after.vals.val[callee]).val = valsOf after callee := by
    simp [valsOf, List.getElem?_eq_getElem new]
  rw [oldRow, argReads _ (List.getElem_mem inside),
    paramReads g blk found entry _ (List.getElem_mem slot), ← newRow] at checked
  exact checked

theorem params_rows {p : ssa.SsaProgram} {callee : Nat} {args : List ssa.ValId}
    {before after : opt.facts.Facts} {vals : List VF}
    (same : RowsAgree before after callee)
    (valid : ParamsOK p callee args vals before) : ParamsOK p callee args vals after := by
  refine params_reads (fun old => ?_) (fun _ _ => rfl)
    (fun _ _ _ _ param _ => congrArg (fun row => getP row param) same.valsOf) valid
  have found := List.getElem?_eq_getElem old
  rw [same.vals] at found
  exact (List.getElem?_eq_some_iff.mp found).1

/-- Direct callees read by an instruction or a terminator in this block. -/
def DirectCallee (block : ssa.SsaBlock) (callee : U32) : Prop :=
  (∃ (i : Nat) (inside : i < block.instrs.val.length)
    (dsts args : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId),
    block.instrs.val[i] = .CallDirect dsts callee args exc) ∨
  (∃ args, block.term = .TailCallDirect callee args)

theorem instr_rows {p : ssa.SsaProgram} {fi : Nat} {instr : ssa.SsaInstr}
    {before after : opt.facts.Facts} (same : RowsAgree before after fi)
    (callees : ∀ dsts id args exc, instr = .CallDirect dsts id args exc →
      RowsAgree before after id.val)
    (valid : InstrOK p fi instr before) : InstrOK p fi instr after := by
  obtain ⟨f, vals, out, defs, fAt, valsAt, transferred, defSites, claims, parameters⟩ := valid
  refine ⟨f, vals, out, defs, fAt, same.vals ▸ valsAt, ?_, defSites, ?_, ?_⟩
  · have agreement := transfer_rets_read (f := f) (literals := alloc.vec.Vec.deref p.literals)
      (instr := instr) (vals := alloc.vec.Vec.deref vals)
      (before := alloc.vec.Vec.deref before.rets) (after := alloc.vec.Vec.deref after.rets)
      (out := alloc.vec.Vec.new VF) (fun dsts id args exc call => by
        simpa using (callees dsts id args exc call).rets)
    exact agreement.symm.trans transferred
  · intro accepted
    exact claims (same.accepted.symm ▸ accepted)
  · intro dsts id args exc call inside accepted
    have rows := callees dsts id args exc call
    exact params_rows rows (parameters dsts id args exc call inside (rows.accepted.symm ▸ accepted))

theorem term_rows {p : ssa.SsaProgram} {fi : Nat} {term : ssa.SsaTerm}
    {before after : opt.facts.Facts} (same : RowsAgree before after fi)
    (callees : ∀ id args, term = .TailCallDirect id args → RowsAgree before after id.val)
    (valid : TermOK p fi term before) : TermOK p fi term after := by
  cases term <;> first | exact True.intro | (try simpa only [TermOK, same.valsOf, same.retsOf] using valid)
  case TailCallDirect id args =>
    have rows := callees id args rfl
    intro inside
    obtain ⟨parameters, returns⟩ := valid inside
    refine ⟨fun accepted => ?_, ?_⟩
    · rw [← same.valsOf]
      exact params_rows rows (parameters (rows.accepted.symm ▸ accepted))
    · simpa only [same.retsOf, rows.retsOf] using returns

theorem block_rows {p : ssa.SsaProgram} {fi : Nat} {block : ssa.SsaBlock}
    {defs : Slice opt.cfg.DefSite} {before after : opt.facts.Facts}
    (same : RowsAgree before after fi)
    (callees : ∀ id, DirectCallee block id → RowsAgree before after id.val)
    (valid : BlockOK p fi block defs before) : BlockOK p fi block defs after := by
  obtain ⟨instructions, edges, term⟩ := valid
  refine ⟨fun i inside => ?_, fun accepted => ?_, ?_⟩
  · exact instr_rows same
      (fun dsts id args exc call => callees id (Or.inl ⟨i, inside, dsts, args, exc, call⟩))
      (instructions i inside)
  · obtain ⟨f, vals, fAt, valsAt, edgeFacts⟩ := edges (same.accepted.symm ▸ accepted)
    exact ⟨f, vals, fAt, same.vals ▸ valsAt, edgeFacts⟩
  · exact term_rows same (fun id args call => callees id (Or.inr ⟨args, call⟩)) term

theorem call_rows {p : ssa.SsaProgram} {fi : Nat} {block : ssa.SsaBlock}
    {before after : opt.facts.Facts} (same : RowsAgree before after fi)
    (callees : ∀ id, DirectCallee block id → RowsAgree before after id.val)
    (valid : CallsOK p fi block before) : CallsOK p fi block after := by
  constructor
  · intro i index dsts id args exc call inside accepted
    have rows := callees id (Or.inl ⟨i, index, dsts, args, exc, call⟩)
    rw [← same.valsOf]
    exact params_rows rows (valid.1 i index dsts id args exc call inside (rows.accepted.symm ▸ accepted))
  · intro id args call inside accepted
    have rows := callees id (Or.inr ⟨args, call⟩)
    rw [← same.valsOf]
    exact params_rows rows (valid.2 id args call inside (rows.accepted.symm ▸ accepted))

/-- A checked function keeps its validity when its own row and the rows of
its executable direct callees agree. -/
theorem checked_rows {p : ssa.SsaProgram} {fi : Usize} {defs : Slice opt.cfg.DefSite}
    {before after : opt.facts.Facts} (same : RowsAgree before after fi.val)
    (callees : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ b (inside : b < f.blocks.val.length), Exec before fi.val b →
      ∀ id, DirectCallee f.blocks.val[b] id → RowsAgree before after id.val)
    (checked : FactValidation.LocallySound p fi defs before) :
    FactValidation.LocallySound p fi defs after := by
  obtain ⟨f, found, checks⟩ := checked
  refine ⟨f, found, fun b inside executable => ?_⟩
  have execBefore := same.execOf.mpr executable
  obtain ⟨calls, blocks⟩ := checks b inside execBefore
  exact ⟨call_rows same (callees f found b inside execBefore) calls, fun accepted =>
    block_rows same (callees f found b inside execBefore) (blocks (same.accepted.symm ▸ accepted))⟩

end BeamcProofs.Opt.Extracted.FactDependencies
