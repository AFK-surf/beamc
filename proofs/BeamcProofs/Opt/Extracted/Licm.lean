import BeamcProofs.Opt.Interf.Base
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.Extracted.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind sidx_ok vidx_ok)

theorem licm_no_retreating_edge {p : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {f : ssa.SsaFunction}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      p.functions fi = ok f)
    (noLoop : opt.cfg.has_retreating_edge f = ok false) :
    opt.licm.licm p fi facts = ok (0#u32, p, facts) := by
  simp [opt.licm.licm, read, noLoop]

/-- A candidate accepted by the actual speculation predicate cannot branch
to an instruction side exit. -/
theorem speculatable_no_side_exit {p : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {ins : ssa.SsaInstr} (candidate : opt.licm.speculatable p fi facts ins = ok true) :
    opt.ir.instr_side_exit ins = ok none := by
  rw [opt.licm.speculatable, bind_eq_ok] at candidate
  obtain ⟨f, _, check⟩ := candidate
  cases ins <;> try rfl
  all_goals
    dsimp only at check
    simp at check
  case Add dst lhs rhs overflow =>
    cases overflow <;> simp_all [opt.ir.instr_side_exit]
  case Sub dst lhs rhs overflow =>
    cases overflow <;> simp_all [opt.ir.instr_side_exit]
  case Mul dst lhs rhs overflow =>
    cases overflow <;> simp_all [opt.ir.instr_side_exit]
  case Prim dsts po args fail =>
    cases fail with
    | none => rfl
    | some _ => cases po <;> simp at check

theorem reduction_check_not_speculatable {p : ssa.SsaProgram} {fi : Std.Usize}
    {facts : opt.facts.Facts} (cost : Std.U32) :
    opt.licm.speculatable p fi facts (.RedsCheck cost) ≠ ok true := by
  simp [opt.licm.speculatable, bind_eq_ok]

/-- Tuple extraction may be moved only when the checked tuple fact covers
the index. This recovers the exact fact consulted by the production pass. -/
theorem speculated_tuple_index {p : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {dst tuple : ssa.ValId} {idx : Std.U32}
    (candidate : opt.licm.speculatable p fi facts (.TupleGet dst tuple idx) = ok true) :
    ∃ arity, opt.facts.Facts.val facts fi tuple = ok (.Tuple arity) ∧ idx < arity := by
  rw [opt.licm.speculatable, bind_eq_ok] at candidate
  obtain ⟨_, _, candidate⟩ := candidate
  rw [bind_eq_ok] at candidate
  obtain ⟨fact, read, candidate⟩ := candidate
  cases fact <;> dsimp only at candidate <;> simp at candidate
  case Tuple arity => exact ⟨arity, read, candidate⟩

private def AvailableBeforeLoop (defs : Slice opt.cfg.DefSite) (body moved : opt.util.BitSet)
    (arg : ssa.ValId) : Prop :=
  bmem moved arg.val = true ∨
    ∃ site, defs.val[arg.val]? = some site ∧ opt.licm.defined_in_loop site body = ok false

private theorem operand_loop {defs : Slice opt.cfg.DefSite} {body moved : opt.util.BitSet}
    {uses : alloc.vec.Vec ssa.ValId}
    (run : opt.licm.operands_invariant_loop defs body moved uses true 0#usize = ok true) :
    ∀ (i : Nat) operand, uses.val[i]? = some operand → AvailableBeforeLoop defs body moved operand := by
  unfold opt.licm.operands_invariant_loop at run
  let inspected (okSoFar : Bool) (k : Nat) : Prop :=
    okSoFar = true → ∀ i, i < k → ∀ operand, uses.val[i]? = some operand →
      AvailableBeforeLoop defs body moved operand
  have complete : inspected true uses.val.length := by
    refine loop_ind _ (fun (state : Bool × Std.Usize) => uses.val.length - state.2.val)
      (fun (checked, k) => k.val ≤ uses.val.length ∧ inspected checked k.val)
      (fun checked => inspected checked uses.val.length) ?_ _ _ (by simp [inspected]) run
    rintro ⟨checked, k⟩ ⟨bound, prefixChecked⟩
    constructor
    · intro result doneAt
      simp only [opt.licm.operands_invariant_loop.body] at doneAt
      split at doneAt
      · simp [bind_eq_ok, contains_eq] at doneAt
      · rename_i finish
        have beyond : uses.val.length ≤ k.val := by simpa using finish
        have exactEnd : k.val = uses.val.length := by omega
        have same : checked = result := by simpa using doneAt
        simpa only [same, exactEnd] using prefixChecked
    · intro next step
      simp only [opt.licm.operands_invariant_loop.body] at step
      split at step
      · rw [bind_eq_ok] at step
        obtain ⟨operand, atOperand, step⟩ := step
        obtain ⟨inside, atValue⟩ := vidx_ok _ _ _ atOperand
        simp only [lift, bind_ok, contains_eq, BeamcProofs.Ssa.cast_usize] at step
        rw [bind_eq_ok] at step
        obtain ⟨nextCheck, test, step⟩ := step
        rw [bind_eq_ok] at step
        obtain ⟨j, advance, step⟩ := step
        simp at step
        subst next
        have nextIndex := add1_ok _ _ advance
        refine ⟨⟨by omega, ?_⟩, by simp only; omega⟩
        intro passed
        subst nextCheck
        have both : checked = true ∧ AvailableBeforeLoop defs body moved operand := by
          cases marked : bmem moved operand.val
          · simp only [marked, Bool.false_eq_true, ↓reduceIte] at test
            rw [bind_eq_ok] at test
            obtain ⟨site, lookup, test⟩ := test
            rw [bind_eq_ok] at test
            obtain ⟨insideLoop, located, test⟩ := test
            cases insideLoop
            · have wasTrue : checked = true := by simpa using test
              obtain ⟨found, eq⟩ := sidx_ok _ _ _ lookup
              have selected := (List.getElem?_eq_getElem found).trans (congrArg some eq.symm)
              exact ⟨wasTrue, .inr ⟨site,
                by simpa only [BeamcProofs.Ssa.cast_usize] using selected, located⟩⟩
            · simp at test
          · exact ⟨by simpa [marked] using test, .inl marked⟩
        intro i below input read
        by_cases earlier : i < k.val
        · exact prefixChecked both.1 i earlier input read
        · have here : i = k.val := by omega
          subst i
          have same : input = operand := Option.some.inj
            (read.symm.trans ((List.getElem?_eq_getElem inside).trans (congrArg some atValue.symm)))
          simpa only [same] using both.2
      · simp at step
  exact fun i operand read => complete rfl i (List.getElem?_eq_some_iff.mp read).1 operand read

/-- Each operand of a production LICM candidate is defined outside the loop
or is already scheduled for hoisting. Undefined and multiply defined values
cannot pass the outside-loop test. -/
theorem invariant_operands {defs : Slice opt.cfg.DefSite} {body moved : opt.util.BitSet}
    {instruction : ssa.SsaInstr}
    (run : opt.licm.operands_invariant defs body moved instruction = ok true) :
    ∃ uses, opt.ir.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      ∀ operand ∈ uses.val, AvailableBeforeLoop defs body moved operand := by
  unfold opt.licm.operands_invariant at run
  rw [bind_eq_ok] at run
  obtain ⟨uses, read, scan⟩ := run
  refine ⟨uses, read, ?_⟩
  intro operand member
  obtain ⟨index, atOperand⟩ := List.mem_iff_getElem?.mp member
  exact operand_loop scan index operand atOperand

end BeamcProofs.Opt.Extracted.Licm
