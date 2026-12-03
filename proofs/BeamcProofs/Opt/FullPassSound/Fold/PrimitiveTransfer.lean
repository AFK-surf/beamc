import BeamcProofs.Opt.FullPassSound.Fold.ReferenceTransfers
import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok add1_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open FactsProofs (gamma)

private theorem primitive_outputs {destinations arguments : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {values : Slice witness.ValFact} {result : alloc.vec.Vec witness.ValFact}
    (run : opt.facts.transfer_loop1 destinations op arguments values
      (alloc.vec.Vec.new witness.ValFact) 0#usize = ok result) :
    ∀ fact ∈ result.val, if destinations.val.length = 1 then
      opt.facts.prim_fact op arguments.deref values = ok fact else fact = .Any := by
  let Valid (out : alloc.vec.Vec witness.ValFact) := ∀ fact ∈ out.val,
    if destinations.val.length = 1 then opt.facts.prim_fact op arguments.deref values = ok fact else fact = .Any
  unfold opt.facts.transfer_loop1 at run
  refine Extracted.loop_partial _ (fun state => Valid state.1) Valid ?_ _ ?_ _ run
  swap
  · intro fact seen
    cases seen
  rintro ⟨before, index⟩ known
  constructor
  · intro after done
    change opt.facts.transfer_loop1.body destinations op arguments values before index = ok (.done after) at done
    simp only [opt.facts.transfer_loop1.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact known
  · rintro ⟨after, next⟩ advance
    change opt.facts.transfer_loop1.body destinations op arguments values before index =
      ok (.cont (after, next)) at advance
    simp only [opt.facts.transfer_loop1.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    rw [bind_eq_ok] at advance
    obtain ⟨written, put, advance⟩ := advance
    rw [bind_eq_ok] at advance
    obtain ⟨nextIndex, _, ended⟩ := advance
    cases Result.ok_injective ended
    intro fact member
    have single : destinations.len = 1#usize ↔ destinations.val.length = 1 := by
      constructor
      · intro h
        exact congrArg UScalar.val h
      · intro h
        exact UScalar.eq_of_val_eq h
    split at put
    · rename_i length
      rw [bind_eq_ok] at put
      obtain ⟨result, computed, pushed⟩ := put
      rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
      rcases member with earlier | same
      · exact known _ earlier
      · rw [ite_eq_left (single.mp length), same]
        exact computed
    · rename_i length
      rw [push_ok _ _ _ put, List.mem_append, List.mem_singleton] at member
      rcases member with earlier | same
      · exact known _ earlier
      · rwa [ite_eq_right (fun h => length (single.mpr h))]

variable {program : Program} {f : ssa.SsaFunction} {base row column : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
  {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
  {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact} {value : FullVal} {dst : ssa.ValId}
  {op : ssa.PrimOp}

/-- A Float type test's representation condition applies to the facts read
by this production transfer at its actual original instruction. -/
def FloatTestOperandIsBoxed (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (row column : Nat) (args : alloc.vec.Vec ssa.ValId) (table : alloc.vec.Vec witness.ValFact) : Prop :=
  ∀ {src : ssa.ValId}, args.val = [src] → opt.facts.get table.deref src = ok .Float →
    ∀ (before : State World) input, ProgramReachable runtime program before →
      before.frame.point.pc = blockPc f base row + column →
      (operand code.entry.params.val src).read before.frame.regs = some input →
      ∃ bits, input = .floatBits bits

/-- The return classes relied upon by production `prim_fact` for intrinsic
BIFs. The other intrinsic tags yield `Any`. -/
def BifFactResult (intrinsic : ssa.InlineBif) (value : FullVal) : Prop :=
  match intrinsic with
  | .TupleSize | .ByteSize | .BitSize => ∃ n, value = .int n ∧ 0 ≤ n ∧ n ≤ fixMax
  | .MathSqrt => ∃ bits, value = .floatBits bits
  | _ => True

/-- Apply the builtin return contract to successful reachable writes from
the exact singleton `Prim.Bif` whose result the production transfer reads. -/
def BifDestinationFacts (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (fi : Usize) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {intrinsic : ssa.InlineBif} {modAtom funAtom : U32} {fail : Option ssa.BlockId}
    {dst : ssa.ValId} {value : FullVal},
    f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.Prim dsts (.Bif intrinsic modAtom funAtom) args fail) →
    dsts.val = [dst] → ReferenceSlotValues code runtime fi fi.val dst.val value →
    BifFactResult intrinsic value

theorem bif_fact_result_valid {intrinsic : ssa.InlineBif} {modAtom funAtom : U32}
    {arguments : Slice ssa.ValId} {table : Slice witness.ValFact} {fact : witness.ValFact}
    {value : FullVal} (correct : BifFactResult intrinsic value)
    (learned : opt.facts.prim_fact (.Bif intrinsic modAtom funAtom) arguments table = ok fact) :
    gamma fact (factValue value) := by
  cases intrinsic <;> simp only [opt.facts.prim_fact] at learned
  all_goals try solve | cases Result.ok_injective learned; trivial
  case MathSqrt =>
    obtain ⟨_, rfl⟩ := correct
    cases Result.ok_injective learned
    trivial
  all_goals
    rw [bind_eq_ok] at learned
    obtain ⟨upper, bound, learned⟩ := learned
    cases Result.ok_injective learned
    obtain ⟨n, rfl, low, high⟩ := correct
    have maxValue := (WP.spec_ok upper).mp (bound ▸ FactsProofs.fix_max_spec)
    change 0 ≤ n ∧ n ≤ upper.val
    rw [maxValue]
    exact ⟨low, high⟩


private theorem compiled_reference_primitive {actual : Block}
    (ordinary : ∀ intrinsic modAtom funAtom, op ≠ .Bif intrinsic modAtom funAtom)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts op args fail) code.link = some actual) :
    ∃ op' exit, CoreToFullSsa.prim op = some op' ∧
      actual = .prim ⟨op', args.val.map (operand code.entry.params.val),
        dsts.val.map (slot code.entry.params.val), exit⟩ := by
  cases op
  case Bif intrinsic modAtom funAtom => exact False.elim (ordinary intrinsic modAtom funAtom rfl)
  all_goals
    simp only [CoreToFullSsa.instr] at lowered
    obtain ⟨op', selected, lowered⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨exit, _, result⟩ := Option.bind_eq_some_iff.mp lowered
    exact ⟨op', exit, selected, (Option.some.inj result).symm⟩

private theorem floating_test_arity {a : List FullVal} {before after : Process World} {trace : Trace}
    {caller : Nat}
    (actual : Prim.eval runtime caller before .isFloat a = .values [value] after trace) :
    a.length = 1 := by
  cases a with
  | nil => cases actual
  | cons first rest =>
    cases rest with
    | nil => rfl
    | cons second rest => cases first <;> cases actual

/-- The exact extracted transfer for a lowered primitive covers all of
its observed result slots, including variable-arity primitives. -/
theorem reference_transfer_primitive {lits : alloc.vec.Vec ssa.LitNode}
    {results : alloc.vec.Vec witness.ValFact} {destinations : alloc.vec.Vec ssa.ValId}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (atRow : f.blocks.val[row]? = some block)
    (atInstruction : block.instrs.val[column]? = some (.Prim dsts op args fail))
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    (boxed : op = .TypeTest .Float → FloatTestOperandIsBoxed code runtime row column args table)
    (builtins : BifDestinationFacts code runtime fi)
    (transfer : opt.facts.transfer f lits.deref (.Prim dsts op args fail) table.deref facts.rets.deref
      (alloc.vec.Vec.new witness.ValFact) = ok results)
    (defines : opt.ir.instr_defs (.Prim dsts op args fail) (alloc.vec.Vec.new ssa.ValId) = ok destinations) :
    TransferFacts (ReferenceSlotValues code runtime fi) fi destinations results := by
  intro k dst fact value found learned observed
  have outs := primitive_outputs transfer fact (List.mem_of_getElem? learned)
  split at outs
  swap
  · cases outs
    trivial
  rename_i single
  have definesOne : dsts.val = [dst] := by
    rw [Dce.production_destinations defines] at found
    change dsts.val[k]? = some dst at found
    obtain ⟨entry, hasOnly⟩ := List.length_eq_one_iff.mp single
    have eq := List.mem_singleton.mp (hasOnly ▸ List.mem_of_getElem? found)
    exact hasOnly.trans (congrArg (fun a => [a]) eq.symm)
  by_cases b : ∃ intrinsic modAtom funAtom, op = .Bif intrinsic modAtom funAtom
  · obtain ⟨_, _, _, rfl⟩ := b
    exact bif_fact_result_valid (builtins atRow atInstruction definesOne observed) outs
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨semantic, exit, selected, rfl⟩ :=
    compiled_reference_primitive (fun intrinsic modAtom funAtom equal => b ⟨intrinsic, modAtom, funAtom, equal⟩) lowered
  have ready : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts op args fail) code.link =
      some (.prim ⟨semantic, args.val.map (operand code.entry.params.val), [slot code.entry.params.val dst], exit⟩) := by
    simpa only [definesOne, List.map_cons, List.map_nil] using lowered
  have writes : dst ∈ verifierDestinations (.Prim dsts op args fail) := by
    simp [verifierDestinations, definesOne]
  cases op <;> simp only [CoreToFullSsa.prim, reduceCtorEq] at selected
  all_goals try solve | cases Result.ok_injective outs; trivial
  case FloatBox =>
    cases Option.some.inj selected
    cases Result.ok_injective outs
    obtain ⟨before, initial, args', callers, consumed, process, trace, _, _, _, read, eval⟩ :=
      reference_slot_write verified fits atRow atInstruction writes ready rfl observed
    cases consumed with
    | nil => cases eval
    | cons argument rest =>
      cases rest with
      | nil =>
        cases argument <;> try solve | cases eval
        case f64 bits =>
          cases eval
          trivial
      | cons second rest => cases argument <;> cases eval
  case TypeTest test =>
    cases test <;> simp only [reduceCtorEq] at selected
    case Float =>
      cases Option.some.inj selected
      obtain ⟨before, initial, args', callers, consumed, process, trace, _, _, _, read, eval⟩ :=
        reference_slot_write verified fits atRow atInstruction writes ready rfl observed
      have width := (List.mapM_eq_some_iff_forall₂.mp read).length_eq
      rw [List.length_map, floating_test_arity eval] at width
      obtain ⟨src, one⟩ := List.length_eq_one_iff.mp width
      have argFits : args.deref.len = 1#usize := by
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val, Slice.length, FactsCheckProofs.deref_val, width]
        rfl
      have atArg : Slice.index_usize args.deref 0#usize = ok src := by
        simp [Slice.index_usize, one]
      simp only [opt.facts.prim_fact, argFits, ite_true, atArg, bind_ok] at outs
      rw [bind_eq_ok] at outs
      obtain ⟨claim, atClaim, outs⟩ := outs
      rw [bind_eq_ok] at outs
      obtain ⟨test, computed, inferred⟩ := outs
      exact reference_transfer_float_test verified fits edgesFit atRow atInstruction definesOne one known
        stored atClaim computed inferred (fun h => boxed rfl one (by simpa only [h] using atClaim)) observed

end BeamcProofs.Opt.FullPassSound.Fold
