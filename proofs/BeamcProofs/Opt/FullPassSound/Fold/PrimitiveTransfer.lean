import BeamcProofs.Opt.FullPassSound.Fold.ReferenceTransfers
import BeamcProofs.Opt.FullPassSound.Fold.CheckedPrimitiveCommit
import BeamcProofs.Opt.FullPassSound.Fold.CheckedUnknownCommit
import BeamcProofs.Opt.FullPassSound.Fold.BitwiseFacts
import BeamcProofs.Opt.FullPassSound.Fold.DivisionFacts
import BeamcProofs.Opt.FullPassSound.Fold.RemainderFacts
import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok add1_ok)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open FactsProofs (gamma)

theorem primitive_outputs {destinations arguments : alloc.vec.Vec ssa.ValId}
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
    {dst : ssa.ValId},
    f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.Prim dsts (.Bif intrinsic modAtom funAtom) args fail) →
    dsts.val = [dst] →
    (∀ {value : FullVal}, ReferenceSlotValues code runtime fi fi.val dst.val value →
      ∃ argVals, BifCallResult intrinsic argVals value ∧
        ∀ {j : Nat} {arg : ssa.ValId} {argVal : FullVal},
          args.val[j]? = some arg → argVals[j]? = some argVal →
          ReferenceSlotValues code runtime fi fi.val arg.val argVal) ∧
    (∀ {before after : State World} {value : FullVal},
      UsesBuiltinResultFact intrinsic →
      ProgramReachable runtime program before →
      before.currentModule = f.mod_atom.val →
      before.frame.point.pc = blockPc f base row + column →
      ReferenceBuiltinTransition runtime program before after →
      (operand code.entry.params.val dst).read after.frame.regs = some value →
      ∃ argVals,
        (args.val.map (operand code.entry.params.val)).mapM (Operand.read before.frame.regs) = some argVals ∧
        BifCallResult intrinsic argVals value)

private theorem slice_index_getElem? {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at h
  cases hget : s.val[i.val]? with
  | none => simp [hget] at h
  | some y => simp [hget] at h; subst h; rfl

private theorem get_fact_range {table : Slice witness.ValFact} {id : ssa.ValId} {fact : witness.ValFact}
    (tableFits : ∀ item ∈ table.val, FactWellFormed item)
    (hget : opt.facts.get table id = ok fact) : FactWellFormed fact := by
  rw [FactsCheckProofs.get_eq, FactsCheckProofs.getP, List.getD_eq_getElem?_getD] at hget
  cases h : table.val[id.val]? with
  | none => rw [h] at hget; cases Result.ok_injective hget; trivial
  | some v => rw [h] at hget; cases Result.ok_injective hget; exact tableFits v (List.mem_of_getElem? h)

theorem bif_call_result_valid {intrinsic : ssa.InlineBif} {modAtom funAtom : U32}
    {arguments : Slice ssa.ValId} {table : Slice witness.ValFact} {fact : witness.ValFact}
    {argVals : List FullVal} {value : FullVal}
    (tableFits : ∀ f ∈ table.val, FactWellFormed f)
    (argFacts : ∀ {j : Nat} {arg : ssa.ValId} {argVal : FullVal} {vf : witness.ValFact},
      arguments.val[j]? = some arg → argVals[j]? = some argVal →
      opt.facts.get table arg = ok vf → gamma vf (factValue argVal))
    (correct : BifCallResult intrinsic argVals value)
    (learned : opt.facts.prim_fact (.Bif intrinsic modAtom funAtom) arguments table = ok fact) :
    gamma fact (factValue value) := by
  cases intrinsic with
  | Element | Hd | Tl | Trunc =>
    cases Result.ok_injective learned; trivial
  | Rem =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, vi1, hvi1, vf1, hvf1, hrem⟩ := learned
      obtain ⟨x, y, rfl, _, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      have hgy := argFacts (slice_index_getElem? hvi1) rfl hvf1
      exact (reference_remainder_fact hgx hgy hrem).1
    · cases Result.ok_injective learned; trivial
  | Div =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, vi1, hvi1, vf1, hvf1, hdiv⟩ := learned
      obtain ⟨x, y, rfl, _, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      have hgy := argFacts (slice_index_getElem? hvi1) rfl hvf1
      exact (reference_division_fact hgx hgy hdiv).1
    · cases Result.ok_injective learned; trivial
  | MathSqrt =>
    obtain ⟨_, rfl⟩ := correct
    cases Result.ok_injective learned
    trivial
  | TupleSize | ByteSize | BitSize =>
    simp only [opt.facts.prim_fact, bind_eq_ok] at learned
    obtain ⟨upper, bound, learned⟩ := learned
    cases Result.ok_injective learned
    obtain ⟨n, rfl, low, high⟩ := correct
    have maxValue := (WP.spec_ok upper).mp (bound ▸ FactsProofs.fix_max_spec)
    change 0 ≤ n ∧ n ≤ upper.val
    rw [maxValue]
    exact ⟨low, high⟩
  | Band =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, vi1, hvi1, vf1, hvf1, hbit⟩ := learned
      obtain ⟨x, y, rfl, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      have hgy := argFacts (slice_index_getElem? hvi1) rfl hvf1
      simpa [factValue] using bit_binary_fact_sound (get_fact_range tableFits hvf0)
        (get_fact_range tableFits hvf1) hgx hgy hbit
    · cases Result.ok_injective learned; trivial
  | Bor =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, vi1, hvi1, vf1, hvf1, hbit⟩ := learned
      obtain ⟨x, y, rfl, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      have hgy := argFacts (slice_index_getElem? hvi1) rfl hvf1
      simpa [factValue] using bit_binary_fact_sound (get_fact_range tableFits hvf0)
        (get_fact_range tableFits hvf1) hgx hgy hbit
    · cases Result.ok_injective learned; trivial
  | Bxor =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, vi1, hvi1, vf1, hvf1, hbit⟩ := learned
      obtain ⟨x, y, rfl, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      have hgy := argFacts (slice_index_getElem? hvi1) rfl hvf1
      simpa [factValue] using bit_binary_fact_sound (get_fact_range tableFits hvf0)
        (get_fact_range tableFits hvf1) hgx hgy hbit
    · cases Result.ok_injective learned; trivial
  | Bsl =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, vi1, hvi1, vf1, hvf1, hsh⟩ := learned
      obtain ⟨x, k, rfl, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      have hgk := argFacts (slice_index_getElem? hvi1) rfl hvf1
      simpa [factValue] using shift_fact_sound (get_fact_range tableFits hvf0)
        (get_fact_range tableFits hvf1) hgx hgk hsh
    · cases Result.ok_injective learned; trivial
  | Bsr =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, vi1, hvi1, vf1, hvf1, hsh⟩ := learned
      obtain ⟨x, k, rfl, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      have hgk := argFacts (slice_index_getElem? hvi1) rfl hvf1
      simpa [factValue] using shift_fact_sound (get_fact_range tableFits hvf0)
        (get_fact_range tableFits hvf1) hgx hgk hsh
    · cases Result.ok_injective learned; trivial
  | Bnot =>
    simp only [opt.facts.prim_fact] at learned
    split at learned
    · simp only [bind_eq_ok] at learned
      obtain ⟨vi0, hvi0, vf0, hvf0, hbnot⟩ := learned
      obtain ⟨x, rfl, rfl⟩ := correct
      have hgx := argFacts (slice_index_getElem? hvi0) rfl hvf0
      exact bnot_fact_sound (get_fact_range tableFits hvf0) hgx hbnot
    · cases Result.ok_injective learned; trivial


private theorem compiled_reference_primitive {actual : Block}
    (ordinary : ∀ intrinsic modAtom funAtom, op ≠ .Bif intrinsic modAtom funAtom)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts op args fail) code.link = some actual) :
    ∃ op' exit, CoreToFullSsa.prim op = some op' ∧
      actual = .prim ⟨CoreToFullSsa.resultRep f dsts.val op', args.val.map (operand code.entry.params.val),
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
    {rep : Bool} (actual : Prim.eval runtime caller before (.isFloat rep) a = .values [value] after trace) :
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
    (tableFits : ∀ fact ∈ table.val, FactWellFormed fact)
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
    obtain ⟨argVals, hcall, hargObs⟩ := (builtins atRow atInstruction definesOne).1 observed
    refine bif_call_result_valid
      (fun x hx => tableFits x (by simpa only [FactsCheckProofs.deref_val] using hx))
      (fun {j arg argVal vf} harg hval hget => ?_) hcall outs
    have harg' : args.val[j]? = some arg := by simpa only [FactsCheckProofs.deref_val] using harg
    have hobs := hargObs harg' hval
    rw [FactsCheckProofs.get_eq, FactsCheckProofs.deref_val, FactsCheckProofs.getP,
      List.getD_eq_getElem?_getD] at hget
    cases hslot : table.val[arg.val]? with
    | none => rw [hslot] at hget; cases Result.ok_injective hget; trivial
    | some claimed =>
      rw [hslot] at hget; cases Result.ok_injective hget
      exact known stored hslot hobs
  obtain ⟨actual, _, lowered⟩ := code.instruction_at atRow atInstruction
  obtain ⟨semantic, exit, selected, rfl⟩ :=
    compiled_reference_primitive (fun intrinsic modAtom funAtom equal => b ⟨intrinsic, modAtom, funAtom, equal⟩) lowered
  have ready : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts op args fail) code.link =
      some (.prim ⟨CoreToFullSsa.resultRep f dsts.val semantic, args.val.map (operand code.entry.params.val),
        [slot code.entry.params.val dst], exit⟩) := by
    simpa only [definesOne, List.map_cons, List.map_nil] using lowered
  have writes : dst ∈ verifierDestinations (.Prim dsts op args fail) := by
    simp [verifierDestinations, definesOne]
  cases op <;> simp only [CoreToFullSsa.prim, reduceCtorEq] at selected
  all_goals (try (obtain rfl := Option.some.inj selected; simp only [CoreToFullSsa.resultRep] at ready))
  all_goals try solve | cases Result.ok_injective outs; trivial
  case FloatBox =>
    cases Option.some.inj selected
    cases Result.ok_injective outs
    obtain ⟨before, initial, args', callers, consumed, process, trace, _, _, _, read, eval⟩ :=
      reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction writes ready rfl observed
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
        reference_slot_write (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits atRow atInstruction writes ready rfl observed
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


/-- A successful lowered generic primitive satisfies the claims accepted
by the witness checker. BIF imports use the separate call-return rule. -/
theorem checked_primitive_result
    {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {failure : Option ssa.BlockId}
    {body : PrimBlock} {table : alloc.vec.Vec witness.ValFact}
    {runtime : Runtime World} {before : State World} {after : Process World} {trace : Trace}
    {consumed results : List FullVal} {index : Nat} {dst : ssa.ValId} {value : FullVal}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some (.Prim destinations op arguments failure))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.Prim destinations op arguments failure)
      code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : LocalDefinitionFacts f literals table.deref returns (.Prim destinations op arguments failure))
    (reads : body.args.mapM (Operand.read before.frame.regs) = some consumed)
    (evaluated : body.op.eval runtime before.currentModule before.process consumed = .values results after trace)
    (width : body.replacements.length = results.length)
    (target : destinations.val[index]? = some dst) (written : results[index]? = some value)
    (boxed : ∀ {arg input}, op = .TypeTest .Float → arguments.val = [arg] →
      opt.facts.get table.deref arg = ok .Float →
      (operand code.entry.params.val arg).read before.frame.regs = some input →
      ∃ bits, input = .floatBits bits) :
    gamma (FactsCheckProofs.getP table.val dst) (factValue value) := by
  have info := checked
  obtain ⟨out, defs, transfer, defines, _⟩ := info
  have definition : defs.val[index]? = some dst := by
    rw [Dce.production_destinations defines]
    exact target
  refine checked_written_value checked defines transfer definition ?_
  intro position dest fact result _ claimed identical
  change result = value at identical
  subst result
  have shape := primitive_outputs (by exact transfer) fact (List.mem_of_getElem? claimed)
  split at shape
  swap
  · cases shape
    trivial
  rename_i singleDest
  have ordinary : ∀ intrinsic modAtom funAtom, op ≠ .Bif intrinsic modAtom funAtom := by
    intro intrinsic modAtom funAtom same
    subst op
    cases failure
    · cases each : destinations.val with
      | nil => simp [CoreToFullSsa.instr, each] at lowered
      | cons first rest => cases rest <;> simp [CoreToFullSsa.instr, each] at lowered
    · cases lowered
  obtain ⟨semantic, exit, loweredOp, same⟩ := compiled_reference_primitive ordinary lowered
  cases Block.prim.inj same
  rw [List.length_map, singleDest] at width
  obtain ⟨single, onlyResult⟩ := List.length_eq_one_iff.mp width.symm
  have valueIs : value = single := by
    rw [onlyResult] at written
    exact List.mem_singleton.mp (List.mem_of_getElem? written)
  subst single
  rw [onlyResult] at evaluated
  cases op <;> simp only [CoreToFullSsa.prim, reduceCtorEq] at loweredOp
  all_goals (try (obtain rfl := Option.some.inj loweredOp; simp only [CoreToFullSsa.resultRep] at evaluated))
  all_goals try solve | cases Result.ok_injective shape; trivial
  case FloatBox =>
    cases Option.some.inj loweredOp
    cases Result.ok_injective shape
    cases consumed with
    | nil => cases evaluated
    | cons input rest =>
      cases rest with
      | nil => cases input <;> try solve | cases evaluated
               cases evaluated
               trivial
      | cons second rest => cases input <;> cases evaluated
  case TypeTest =>
    cases ‹ssa.TypeTest› <;> simp only [reduceCtorEq] at loweredOp
    case Float =>
      cases Option.some.inj loweredOp
      have arity := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
      rw [List.length_map, floating_test_arity evaluated] at arity
      obtain ⟨src, one⟩ := List.length_eq_one_iff.mp arity
      have argFits : arguments.deref.len = 1#usize := by
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val, Slice.length, FactsCheckProofs.deref_val, arity]
        rfl
      have atArg : Slice.index_usize arguments.deref 0#usize = ok src := by
        simp [Slice.index_usize, one]
      simp only [opt.facts.prim_fact, argFits, ite_true, atArg, bind_ok] at shape
      rw [bind_eq_ok] at shape
      obtain ⟨claim, readClaim, shape⟩ := shape
      rw [bind_eq_ok] at shape
      obtain ⟨test, computed, inferred⟩ := shape
      have srcScope := code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit site.atRow found lowered
        (id := src) (by simp [Compaction.blockOperands, one])
      change ReferenceValueInScope code src (site.pc base) at srcScope
      rw [← current] at srcScope
      change ((arguments.val.map (operand code.entry.params.val)).mapM
        (Operand.read before.frame.regs)) = some consumed at reads
      rw [one] at reads
      cases actual : (operand code.entry.params.val src).read before.frame.regs with
      | none => simp [actual] at reads
      | some input =>
        have consumes : consumed = [input] := by simpa [actual] using reads.symm
        subst consumed
        have gammaSrc := known srcScope actual
        have fromSlot := readClaim
        rw [FactsCheckProofs.get_eq] at fromSlot
        rw [Result.ok_injective fromSlot] at gammaSrc
        exact float_type_test_fact gammaSrc (fun eq =>
          boxed rfl one (eq ▸ readClaim) actual) computed inferred evaluated


/-- A linked builtin's result obeys the checked destination claim at the
actual write. The only restricted return classes are the production BIF
facts already certified by the runtime contract. -/
theorem ScopedFacts.commit_builtin
    {fi : Usize} {literals : Slice ssa.LitNode} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
    {intrinsic : ssa.InlineBif} {m n : U32}
    {table : alloc.vec.Vec witness.ValFact}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some (.Prim dsts (.Bif intrinsic m n) args fail))
    (current : before.frame.point.pc = site.pc base)
    (inModule : before.currentModule = f.mod_atom.val)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      (dsts.val.map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after (dsts.val.map (slot code.entry.params.val)))
    (observed : ReferenceBuiltinTransition runtime program before after)
    (beforeReached : ProgramReachable runtime program before)
    (known : ScopedFacts code table.deref before.frame.point.pc before.frame.regs)
    (tableFits : ∀ fact ∈ table.val, FactWellFormed fact)
    (checked : LocalDefinitionFacts f literals table.deref returns (.Prim dsts (.Bif intrinsic m n) args fail))
    (builtins : BifDestinationFacts code runtime fi) :
    ScopedFacts code table.deref after.frame.point.pc after.frame.regs := by
  intro id value scope read
  refine known.commit_observed rows found adjacent edge transfer ?_ scope read
  intro dst value member scope read
  have info := checked
  obtain ⟨out, defs, transferred, defines, _⟩ := info
  have ids : defs.val = dsts.val := Dce.production_destinations defines
  change dst ∈ dsts.val at member
  obtain ⟨index, destination⟩ := List.mem_iff_getElem?.mp (ids.symm ▸ member)
  rw [FactsCheckProofs.deref_val]
  refine checked_written_value checked defines transferred destination ?_
  intro resultIndex resultDst fact result defined learned valid
  change result = value at valid
  subst result
  have rule := primitive_outputs (by exact transferred) fact (List.mem_of_getElem? learned)
  split at rule
  swap
  · cases rule
    trivial
  rename_i singleton
  obtain ⟨first, single⟩ := List.length_eq_one_iff.mp singleton
  have atDst : dst = first := List.mem_singleton.mp (single ▸ member)
  subst first
  by_cases used : UsesBuiltinResultFact intrinsic
  swap
  · have hany : fact = .Any := by
      cases intrinsic <;> first | exact (used True.intro).elim | exact (Result.ok_injective rule).symm
    rw [hany]; trivial
  obtain ⟨argVals, hmapM, hcall⟩ :=
    (builtins site.atRow found single).2 used beforeReached inModule current observed read
  obtain ⟨compiled, _, lowers⟩ := code.instruction_at site.atRow found
  have hlowersFail : fail = none := by
    cases fail with
    | none => rfl
    | some _ => cases lowers
  subst hlowersFail
  have hcompiled : compiled = .control (.callImport m.val n.val
      (args.val.map (operand code.entry.params.val)) (.keep (slot code.entry.params.val dst))) := by
    simp only [CoreToFullSsa.instr, single] at lowers
    exact (Option.some.inj lowers).symm
  subst compiled
  refine bif_call_result_valid
    (fun x hx => tableFits x (by simpa only [FactsCheckProofs.deref_val] using hx))
    (fun {j arg argVal vf} harg hval hget => ?_) hcall rule
  have harg' : args.val[j]? = some arg := by simpa only [FactsCheckProofs.deref_val] using harg
  have hargMem : arg ∈ args.val := List.mem_of_getElem? harg'
  have hargScope : ReferenceValueInScope code arg before.frame.point.pc := by
    rw [current]
    exact code.instruction_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) fits edgesFit site.atRow found lowers
      (by simp [Compaction.blockOperands, controlOperands]; exact ⟨arg, hargMem, rfl⟩)
  have hargRead : (operand code.entry.params.val arg).read before.frame.regs = some argVal := by
    have hforall := List.mapM_eq_some_iff_forall₂.mp hmapM
    have hrel := List.forall₂_iff_get.mp hforall
    have hjLt : j < (args.val.map (operand code.entry.params.val)).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp harg').1
    have hjLt2 : j < argVals.length := hrel.1 ▸ hjLt
    have hgetOp : (args.val.map (operand code.entry.params.val))[j] = operand code.entry.params.val arg := by
      simp [List.getElem_map, (List.getElem?_eq_some_iff.mp harg').2]
    have hgetVal : argVals[j] = argVal := (List.getElem?_eq_some_iff.mp hval).2
    have hstep := hrel.2 j hjLt hjLt2
    simpa only [List.get_eq_getElem, hgetOp, hgetVal] using hstep
  have hkn := known hargScope hargRead
  rw [FactsCheckProofs.get_eq] at hget
  rwa [← Result.ok_injective hget]

end BeamcProofs.Opt.FullPassSound.Fold
