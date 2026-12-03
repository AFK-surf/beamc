import BeamcProofs.Opt.Extracted.Sroa
import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (read_row)

/-- A successful return probe identifies the exact singleton operand. -/
theorem return_value_sound {term : ssa.SsaTerm} {value : ssa.ValId} {valid : Bool}
    (run : opt.sroa.return_value term = ok (valid, some value)) :
    valid = true ∧ ∃ values, term = .Return values ∧ values.val = [value] := by
  cases term <;> try solve | simp [opt.sroa.return_value] at run
  rename_i values
  simp only [opt.sroa.return_value] at run
  split at run
  · rename_i single
    obtain ⟨actual, read, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨id, row⟩ := List.length_eq_one_iff.mp (congrArg UScalar.val single)
    have found := read_row read
    change values.val[0]? = some value at found
    rw [row] at found
    exact ⟨rfl, values, rfl, row.trans (congrArg List.singleton (by simpa using found))⟩
  · simp at run

/-- Every accepted return site has a production definition-site witness
for a tuple of exactly the requested arity. Other legal terminators do
not return an operand. -/
inductive TupleTerminator (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (arity : U32) (term : ssa.SsaTerm) : Prop where
  | other : opt.sroa.return_value term = ok (true, none) → TupleTerminator f defs arity term
  | tuple {value : ssa.ValId} {valid : Bool} :
      opt.sroa.return_value term = ok (valid, some value) →
      opt.sroa.returns_tuple f defs.deref value arity = ok true → TupleTerminator f defs arity term

private structure ReturnPrefix (f : ssa.SsaFunction) (defs : alloc.vec.Vec opt.cfg.DefSite) (arity : U32)
    (valid seen : Bool) (i : Usize) : Prop where
  bound : i.val ≤ f.blocks.val.length
  validRows : valid = true → ∀ j row, j < i.val → f.blocks.val[j]? = some row →
    TupleTerminator f defs arity row.term
  returnSeen : seen = true → ∃ j row value good,
    j < i.val ∧ f.blocks.val[j]? = some row ∧ opt.sroa.return_value row.term = ok (good, some value)

private theorem scan_returns {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite} {arity : U32}
    {valid seen : Bool}
    (run : opt.sroa.returns_fresh_tuple_loop f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types arity defs true false 0#usize = ok (valid, seen)) :
    ReturnPrefix f defs arity valid seen f.blocks.len := by
  unfold opt.sroa.returns_fresh_tuple_loop at run
  refine loop_partial _ (fun (good, saw, cursor) => ReturnPrefix f defs arity good saw cursor)
    (fun (good, saw) => ReturnPrefix f defs arity good saw f.blocks.len) ?_ _ ?_ _ run
  · rintro ⟨good, saw, cursor⟩ prior
    constructor
    · intro result stop
      simp only [opt.sroa.returns_fresh_tuple_loop.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i past
        have inBounds : cursor ≤ f.blocks.len := prior.bound
        have done : cursor = f.blocks.len := le_antisymm inBounds (le_of_not_gt past)
        cases Result.ok_injective stop
        exact done ▸ prior
    · rintro ⟨nextValid, nextSeen, next⟩ advance
      simp only [opt.sroa.returns_fresh_tuple_loop.body] at advance
      split at advance
      · obtain ⟨row, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨permitted, value⟩, probed, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨valid, found⟩, checked, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, increment, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective advance
        have inc := add1_ok _ _ increment
        have lookup := read_row read
        have index := (List.getElem?_eq_some_iff.mp lookup).1
        have eligible (okRow : valid = true) : TupleTerminator f defs arity row.term := by
          cases value with
          | none =>
            cases Result.ok_injective checked
            exact .other (by simpa [okRow] using probed)
          | some value =>
            obtain ⟨_, proof, checked⟩ := (bind_eq_ok _ _ _).mp checked
            cases Result.ok_injective checked
            exact .tuple probed (by simpa [okRow] using proof)
        refine ⟨by omega, ?_, ?_⟩
        · intro pass j other below otherRead
          obtain ⟨was, current⟩ := Bool.and_eq_true_iff.mp pass
          by_cases earlier : j < cursor.val
          · exact prior.validRows was j other earlier otherRead
          · have same : j = cursor.val := by omega
            subst j
            rw [lookup] at otherRead
            cases otherRead
            exact eligible current
        · intro returns
          rcases Bool.or_eq_true_iff.mp returns with earlier | current
          · obtain ⟨j, earlierRow, operand, valid, below, read, probe⟩ := prior.returnSeen earlier
            exact ⟨j, earlierRow, operand, valid, by omega, read, probe⟩
          · cases value with
            | none => cases Result.ok_injective checked; contradiction
            | some v => exact ⟨cursor.val, row, v, permitted, by omega, lookup, probed⟩
      · cases Result.ok_injective advance
  · refine ⟨by scalar_tac, ?_, by simp⟩
    intro _ j _ below _
    scalar_tac

structure TupleCandidate (f : ssa.SsaFunction) (arity : U32) where
  definitions : alloc.vec.Vec opt.cfg.DefSite
  definitionsAre : opt.cfg.def_sites f = ok definitions
  boxed : f.conv = .Boxed
  signature : f.ret_types.val = [.Term]
  exportedBody : opt.callgraph.is_nif_stub f = ok false
  terminators : ∀ row ∈ f.blocks.val, TupleTerminator f definitions arity row.term
  returns : ∃ row ∈ f.blocks.val, ∃ values : alloc.vec.Vec ssa.ValId, row.term = .Return values

/-- The whole production candidate scan uses the calculated definition
sites and rules out tail calls and malformed single-result returns. -/
theorem candidate_sound {f : ssa.SsaFunction} {arity : U32}
    (run : opt.sroa.returns_fresh_tuple f arity = ok true) : Nonempty (TupleCandidate f arity) := by
  simp only [opt.sroa.returns_fresh_tuple] at run
  split at run
  · simp at run
  · rename_i lengthOne
    obtain ⟨ret, retRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨typeDiff, typeCheck, run⟩ := (bind_eq_ok _ _ _).mp run
    cases typeDiff with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨convDiff, convCheck, run⟩ := (bind_eq_ok _ _ _).mp run
      cases convDiff with
      | true => simp at run
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨nif, nifCheck, run⟩ := (bind_eq_ok _ _ _).mp run
        cases nif with
        | true => simp at run
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨defs, defSites, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨good, seen⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
          change (if good = true then ok seen else ok false) = ok true at run
          split at run
          · rename_i accepted
            have seenReturn := Result.ok_injective run
            have scan := scan_returns scanned
            have boxed : f.conv = .Boxed := by
              generalize rep : f.conv = conv at convCheck
              cases conv <;> first | rfl | simp [core.cmp.PartialEq.ne.trait_default,
                core.cmp.PartialEq.ne.default, ssa.CallConv.Insts.CoreCmpPartialEqCallConv.eq,
                ssa.CallConv.read_discriminant] at convCheck
            have termType : ret = .Term := by
              cases ret <;> first | rfl | simp [core.cmp.PartialEq.ne.trait_default,
                core.cmp.PartialEq.ne.default, ssa.ValType.Insts.CoreCmpPartialEqValType.eq,
                ssa.ValType.read_discriminant] at typeCheck
            have signature : f.ret_types.val = [.Term] := by
              have length : f.ret_types.val.length = 1 := by simpa using lengthOne
              obtain ⟨id, row⟩ := List.length_eq_one_iff.mp length
              have first := read_row retRead
              change f.ret_types.val[0]? = some ret at first
              rw [row, termType] at first
              rw [row]
              simpa using first
            refine ⟨⟨defs, defSites, boxed, signature, nifCheck, ?_, ?_⟩⟩
            · intro row member
              obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp member
              have inside := (List.getElem?_eq_some_iff.mp found).1
              exact scan.validRows accepted j row inside found
            · obtain ⟨_, row, _, _, _, found, probe⟩ := scan.returnSeen seenReturn
              obtain ⟨_, values, returned, _⟩ := return_value_sound probe
              exact ⟨row, List.mem_of_getElem? found, values, returned⟩
          · simp at run

end BeamcProofs.Opt.Extracted.Sroa
