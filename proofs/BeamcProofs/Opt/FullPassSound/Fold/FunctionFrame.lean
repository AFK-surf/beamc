import BeamcProofs.Opt.FullPassSound.Fold.Production
import BeamcProofs.Opt.FullPassSound.Fold.DomBranches
import BeamcProofs.Opt.FullPassSound.Fold.InstructionFrame
import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std
open BeamcCore.Opt

/-- Surviving blocks keep their parameter vector and instruction count.
Cleared blocks retain their identity and parameter vector, with an empty body. -/
structure RowShape (source target : ssa.SsaBlock) : Prop where
  id : target.id = source.id
  params : target.params = source.params
  width : target.instrs.val.length = source.instrs.val.length ∨ target.instrs.val.length = 0

theorem RowShape.refl (block : ssa.SsaBlock) : RowShape block block :=
  ⟨rfl, rfl, .inl rfl⟩

theorem RowShape.trans {source middle target : ssa.SsaBlock}
    (a : RowShape source middle) (b : RowShape middle target) : RowShape source target := by
  refine ⟨b.id.trans a.id, b.params.trans a.params, ?_⟩
  rcases b.width with kept | empty
  · simpa only [kept] using a.width
  · exact .inr empty

theorem RowChange.only_row {atoms fi facts useExec defs b functions updated}
    (changeAt : RowChange atoms fi facts useExec defs b functions updated)
    {f : ssa.SsaFunction} (sourceAt : functions.val[fi.val]? = some f) :
    ∃ old new, f.blocks.val[b.val]? = some old ∧
      updated = replaceRow functions f fi b new ∧ RowShape old new := by
  cases changeAt with
  | @inactive source block _ _ found blockAt =>
    have same := Option.some.inj (found.symm.trans sourceAt)
    subst source
    exact ⟨block, _, blockAt, rfl, ⟨rfl, rfl, .inr rfl⟩⟩
  | @active source block middle current edited values pruned _ found blockAt sweep currentAt editedAt _ _ =>
    have matching := Option.some.inj (found.symm.trans sourceAt)
    subst source
    obtain ⟨instructions, arena, width⟩ := sweep.row_frame sourceAt blockAt
    have selected : middle.val[fi.val]? =
        some { f with blocks := f.blocks.set b { block with instrs := instructions } } := by
      rw [arena]
      exact vector_get_set (List.getElem?_eq_some_iff.mp sourceAt).1
    have same := Option.some.inj (currentAt.symm.trans selected)
    subst current
    have atRow :
        (f.blocks.set b { block with instrs := instructions }).val[b.val]? =
          some { block with instrs := instructions } :=
      vector_get_set (List.getElem?_eq_some_iff.mp blockAt).1
    have sameBlock := Option.some.inj (editedAt.symm.trans atRow)
    subst edited
    refine ⟨block, { block with instrs := instructions, term := pruned.getD block.term },
      blockAt, ?_, ⟨rfl, rfl, .inl width⟩⟩
    simp only [replaceRow, arena, vector_set_twice]

structure FunctionShape (source target : ssa.SsaFunction) : Prop where
  codeOnly : { target with blocks := source.blocks } = source
  width : target.blocks.val.length = source.blocks.val.length
  rows : ∀ {index : Nat} {row : ssa.SsaBlock}, source.blocks.val[index]? = some row →
    ∃ replacement, target.blocks.val[index]? = some replacement ∧ RowShape row replacement

theorem FunctionShape.header {source target : ssa.SsaFunction}
    (shape : FunctionShape source target) : SameFunctionHeader source target := by
  have code := shape.codeOnly
  have id := congrArg ssa.SsaFunction.id code
  have mod_atom := congrArg ssa.SsaFunction.mod_atom code
  have fun_atom := congrArg ssa.SsaFunction.fun_atom code
  have conv := congrArg ssa.SsaFunction.conv code
  have param_types := congrArg ssa.SsaFunction.param_types code
  have ret_types := congrArg ssa.SsaFunction.ret_types code
  exact ⟨id, mod_atom, fun_atom, conv, param_types, ret_types⟩

private theorem functionShape_set {source current : ssa.SsaFunction} {b : Usize}
    {old new : ssa.SsaBlock} (shape : FunctionShape source current)
    (atRow : current.blocks.val[b.val]? = some old) (replacement : RowShape old new) :
    FunctionShape source { current with blocks := current.blocks.set b new } := by
  refine ⟨shape.codeOnly, ?_, ?_⟩
  · simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using shape.width
  · intro index block found
    obtain ⟨previous, previousAt, preserves⟩ := shape.rows found
    by_cases same : index = b.val
    · subst index
      have sameRow := Option.some.inj (atRow.symm.trans previousAt)
      subst previous
      exact ⟨new, vector_get_set (List.getElem?_eq_some_iff.mp atRow).1, preserves.trans replacement⟩
    · refine ⟨previous, ?_, preserves⟩
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm same)]
      exact previousAt

theorem RowSweep.function_frame {atoms fi facts useExec defs start initial cursor updated}
    (sweep : RowSweep atoms fi facts useExec defs start initial cursor updated)
    {f : ssa.SsaFunction} (sourceAt : initial.val[fi.val]? = some f) :
    ∃ result, updated = initial.set fi result ∧ FunctionShape f result := by
  induction sweep with
  | start =>
    exact ⟨f, (vector_set_self sourceAt).symm, ⟨rfl, rfl, fun found => ⟨_, found, .refl _⟩⟩⟩
  | @next index before after _ changed ih =>
    obtain ⟨current, arena, shape⟩ := ih
    have currentAt : before.val[fi.val]? = some current := by
      rw [arena]
      exact vector_get_set (List.getElem?_eq_some_iff.mp sourceAt).1
    obtain ⟨old, new, atRow, updatedArena, preserves⟩ := changed.only_row currentAt
    refine ⟨{ current with blocks := current.blocks.set index new }, ?_,
      functionShape_set shape atRow preserves⟩
    rw [updatedArena, replaceRow, arena, vector_set_twice]

private theorem position_constant (value : Bool) (n : Nat) :
    Compaction.position (fun _ => value) n = if value then n else 0 := by
  induction n with
  | zero => cases value <;> rfl
  | succ n ih => cases value <;> simp [Compaction.position_next, ih]

/-- The selected function's executable rows are retained in the reference
layout. Only the instruction positions of cleared rows are omitted. -/
theorem FoldExecution.function_edit {input output fi initial final useExec}
    (run : FoldExecution input output fi initial final useExec) :
    ∃ edit : FunctionEdit input output fi,
      edit.original = run.original ∧ FunctionShape edit.original edit.updated := by
  obtain ⟨midFn, arena, midShape⟩ := run.rows.function_frame run.sourceAt
  have midAt : run.swept.val[fi.val]? = some midFn := by
    rw [arena]
    exact vector_get_set (List.getElem?_eq_some_iff.mp run.sourceAt).1
  have midEq : run.mid = midFn := Option.some.inj (run.midAt.symm.trans midAt)
  obtain ⟨domCodeOnly, domWidth, domRows⟩ := fold_dom_branches_spec run.domBranches
  have shape : FunctionShape run.original run.finalFn := by
    refine ⟨?_, domWidth.trans (midEq ▸ midShape.width), ?_⟩
    · have h1 := domCodeOnly
      have h2 := midShape.codeOnly
      rw [midEq] at h1
      generalize hr : run.original = orig at h2 ⊢
      generalize hf : run.finalFn = fin at h1 ⊢
      cases orig
      cases midFn
      cases fin
      simp only [ssa.SsaFunction.mk.injEq, true_and] at h1 h2 ⊢
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h2
      exact h1
    · intro index row found
      obtain ⟨midRow, atMid, midPres⟩ := midShape.rows found
      rw [← midEq] at atMid
      have bound : index < run.mid.blocks.val.length := (List.getElem?_eq_some_iff.mp atMid).1
      have fits : index < 2 ^ UScalarTy.Usize.numBits := by
        have hmax : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
          simp [Usize.max, Usize.numBits]
        have hval : index < Usize.max := bound.trans_le run.mid.blocks.slice.property
        omega
      let idxU : Usize := UScalar.ofNatCore index fits
      have atMidU : run.mid.blocks.val[idxU.val]? = some midRow := by
        simpa [idxU, UScalar.ofNatCore_val_eq] using atMid
      obtain ⟨finalRow, atFinal, hId, hParams, hInstrs, _⟩ := domRows atMidU
      have atFinalN : run.finalFn.blocks.val[index]? = some finalRow := by
        simpa [idxU, UScalar.ofNatCore_val_eq] using atFinal
      exact ⟨finalRow, atFinalN, midPres.trans ⟨hId, hParams, .inl (by rw [hInstrs])⟩⟩
  let keep := fun (row _ : Nat) =>
    decide (((run.finalFn.blocks.val[row]?.map (·.instrs.val.length)).getD 0) ≠ 0)
  refine ⟨⟨run.original, run.finalFn, run.sourceAt, run.tables.trans ?_, shape.header, keep,
    shape.width, ?_⟩, rfl, shape⟩
  · rw [run.outputFunctions, arena, vector_set_twice]
  · intro row old found
    obtain ⟨new, atRow, preserves⟩ := shape.rows found
    refine ⟨new, atRow, ?_⟩
    simp only [keep, atRow, Option.map_some, Option.getD_some, position_constant]
    rcases preserves.width with same | empty
    · by_cases h : new.instrs.val.length = 0
      · simp [h]
      · simp [same]
    · simp [empty]

end BeamcProofs.Opt.FullPassSound.Fold
