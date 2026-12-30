import BeamcProofs.Opt.FullPassSound.Licm.Preheader

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Extracted (loop_partial)

private abbrev Functions := alloc.vec.Vec ssa.SsaFunction
private abbrev Params := alloc.vec.Vec ssa.ValId

private theorem new_value_allocation {f result : ssa.SsaFunction} {fi : Usize}
    {fx fx' : opt.facts.Facts} {value : ssa.ValId} {ty : ssa.ValType} {fact : witness.ValFact}
    (run : opt.rewrite.new_val f fx fi ty fact = ok (value, result, fx')) :
    value = UScalar.cast .U32 f.val_types.len ∧
      result.val_types.val = f.val_types.val ++ [ty] := by
  simp only [opt.rewrite.new_val, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨types, pushed, _, _, done⟩ := run
  cases Result.ok_injective done
  exact ⟨rfl, push_ok _ _ _ pushed⟩

/-- The allocated parameters use consecutive value IDs and extend the
table without changing any of the original value types. -/
structure FreshParameterSlots (f grown : ssa.SsaFunction) (params fresh : Params) : Prop where
  width : fresh.val.length = params.val.length
  typeCount : grown.val_types.val.length = f.val_types.val.length + params.val.length
  oldTypes : ∀ i, i < f.val_types.val.length →
    grown.val_types.val[i]? = f.val_types.val[i]?
  slotIds : ∀ i id, fresh.val[i]? = some id → id.val = (f.val_types.val.length + i) % 2 ^ 32

private structure AllocationPrefix (fi : Usize) (f : ssa.SsaFunction) (params : Params)
    (fs : Functions) (cursor : Usize) (acc : Params) : Prop where
  cursorBound : cursor.val ≤ params.val.length
  width : acc.val.length = cursor.val
  selected : ∃ fn, fs.val[fi.val]? = some fn ∧
    fn.val_types.val.length = f.val_types.val.length + cursor.val ∧
    (∀ i, i < f.val_types.val.length → fn.val_types.val[i]? = f.val_types.val[i]?)
  slotIds : ∀ i id, acc.val[i]? = some id → id.val = (f.val_types.val.length + i) % 2 ^ 32

theorem preheader_fresh_parameter_slots {original grown : Functions} {fi : Usize}
    {f g : ssa.SsaFunction} {fx fx' : opt.facts.Facts} {params fresh : Params}
    (located : original.val[fi.val]? = some f)
    (allocated : opt.licm.preheader_loop1 original fi fx 0#usize params
      (alloc.vec.Vec.with_capacity _ params.len) = ok (grown, fx', fresh))
    (found : grown.val[fi.val]? = some g) :
    FreshParameterSlots f g params fresh := by
  unfold opt.licm.preheader_loop1 at allocated
  have done := loop_partial _
    (fun (fs, _, i, acc) => AllocationPrefix fi f params fs i acc)
    (fun (fs, _, acc) => ∃ fn, fs.val[fi.val]? = some fn ∧ FreshParameterSlots f fn params acc)
    (by
      rintro ⟨fs, facts, i, acc⟩ inv
      constructor
      · rintro ⟨out, outFacts, outAcc⟩ complete
        simp only [opt.licm.preheader_loop1.body] at complete
        split at complete
        · simp [bind_eq_ok] at complete
        · rename_i past
          cases Result.ok_injective complete
          have atEnd : i.val = params.val.length :=
            Nat.le_antisymm inv.cursorBound (Nat.le_of_not_gt (by simpa using past))
          obtain ⟨fn, atFn, size, types⟩ := inv.selected
          exact ⟨fn, atFn, inv.width.trans atEnd, size.trans (congrArg _ atEnd), types, inv.slotIds⟩
      · rintro ⟨next, nextFacts, ix, added⟩ continuation
        simp only [opt.licm.preheader_loop1.body] at continuation
        split at continuation
        swap
        · cases Result.ok_injective continuation
        rename_i inside
        simp only [lift, bind_ok] at continuation
        iterate 4
          rw [bind_eq_ok] at continuation
          obtain ⟨_, _, continuation⟩ := continuation
        rw [bind_eq_ok] at continuation
        obtain ⟨⟨old, put⟩, read, continuation⟩ := continuation
        change Std.bind (opt.rewrite.new_val old facts fi _ _) _ = _ at continuation
        rw [bind_eq_ok] at continuation
        obtain ⟨⟨value, updated, facts'⟩, newValue, continuation⟩ := continuation
        change Std.bind (alloc.vec.Vec.push acc value) _ = _ at continuation
        rw [bind_eq_ok] at continuation
        obtain ⟨acc', pushed, continuation⟩ := continuation
        rw [bind_eq_ok] at continuation
        obtain ⟨index, advanced, continuation⟩ := continuation
        obtain ⟨bound, looked, rfl⟩ := vidx_mut_ok _ _ _ _ read
        change ok (cont (fs.set fi updated, facts', index, acc')) = ok (cont _) at continuation
        cases Result.ok_injective continuation
        obtain ⟨fn, atFn, oldSize, oldTypes⟩ := inv.selected
        have same : old = fn := by
          have oldAt : fs.val[fi.val]? = some old := List.getElem?_eq_some_iff.mpr ⟨bound, looked.symm⟩
          exact Option.some.inj (oldAt.symm.trans atFn)
        subst fn
        obtain ⟨freshId, grownTypes⟩ := new_value_allocation newValue
        have newCursor := add1_ok _ _ advanced
        have accList := push_ok _ _ _ pushed
        refine ⟨?_, ?_, ⟨updated, ?_, ?_, ?_⟩, ?_⟩
        · rw [newCursor]
          have inside' : i.val < params.val.length := by simpa using inside
          omega
        · simp only [accList, List.length_append, List.length_singleton, inv.width, newCursor]
        · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self bound]
        · rw [grownTypes, List.length_append, List.length_singleton, oldSize, newCursor, Nat.add_assoc]
        · intro j oldBound
          rw [grownTypes, List.getElem?_append_left (by rw [oldSize]; omega)]
          exact oldTypes j oldBound
        · intro j id lookup
          rw [accList] at lookup
          by_cases prior : j < acc.val.length
          · rw [List.getElem?_append_left prior] at lookup
            exact inv.slotIds j id lookup
          · have last : j = acc.val.length := by
              have bounded := (List.getElem?_eq_some_iff.mp lookup).1
              rw [List.length_append, List.length_singleton] at bounded
              omega
            subst j
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at lookup
            have sameId : value = id := Option.some.inj lookup
            subst id
            rw [freshId, UScalar.cast_val_eq]
            simp only [alloc.vec.Vec.len_val, oldSize, inv.width, UScalarTy.U32_numBits_eq])
    _ ⟨by simp, rfl, ⟨f, located, by simp, fun _ _ => rfl⟩,
      by change ∀ (i : Nat) (id : ssa.ValId), ([] : List ssa.ValId)[i]? = some id → _; simp⟩ _ allocated
  obtain ⟨fn, actual, shape⟩ := done
  cases Option.some.inj (actual.symm.trans found)
  exact shape

theorem AppendedPreheader.freshSlots {before after : ssa.SsaProgram} {fi header ph : Usize}
    {fx fx' : opt.facts.Facts} {outside : alloc.vec.Vec U32}
    (created : AppendedPreheader before after fi header ph fx fx' outside) :
    FreshParameterSlots created.source created.updated created.originalHeader.params created.fresh := by
  obtain ⟨bound, fn⟩ := vidx_ok _ _ _ created.sourceRead
  exact preheader_fresh_parameter_slots (List.getElem?_eq_some_iff.mpr ⟨bound, fn.symm⟩)
    created.allocated created.updatedAt

end BeamcProofs.Opt.FullPassSound.Licm
