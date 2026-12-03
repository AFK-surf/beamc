import BeamcProofs.Opt.Extracted.DualAbiWrapper

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok sidx_ok vidx_ok)
open Specret (Instructions Values read_row)
open MergeBlocks (clone_instr)

private theorem box_result_step {sr : Slice ssa.ValType} {original types nextTypes : Types}
    {facts known nextKnown : ValFacts} {rs rs' outs outs' : Values} {code code' : Instructions} {i j : Usize}
    (run : opt.dualabi.specialize_loop8.body sr original facts i types known rs outs code =
      ok (.cont (j, nextTypes, nextKnown, rs', outs', code'))) :
    i + 1#usize = ok j ∧ ∃ requested raw boxed emitted,
      sr.val[i.val]? = some requested ∧
      BoxConversion requested original.val[i.val]? raw emitted boxed ∧
      rs'.val = rs.val ++ [raw] ∧ outs'.val = outs.val ++ [boxed] ∧ code'.val = code.val ++ emitted := by
  simp only [opt.dualabi.specialize_loop8.body, lift, bind_ok] at run
  split at run
  · obtain ⟨requested, ty, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨within, value⟩ := sidx_ok _ _ _ ty
    have chosen := (List.getElem?_eq_getElem within).trans (congrArg some value.symm)
    obtain ⟨moreTypes, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨moreFacts, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨moreResults, resultPush, run⟩ := (bind_eq_ok _ _ _).mp run
    let raw := UScalar.cast .U32 types.len
    have copied {newOut : Values} {newCode : Instructions} {newTypes : Types} {newKnown : ValFacts}
        (skip : requested ≠ .I64 ∧ requested ≠ .F64 ∨ original.val[i.val]? ≠ some .Term)
        (run : (do
          let out ← alloc.vec.Vec.push outs raw
          ok (moreTypes, moreFacts, out, code)) = ok (newTypes, newKnown, newOut, newCode)) :
        ∃ boxed emitted, BoxConversion requested original.val[i.val]? raw emitted boxed ∧
          newOut.val = outs.val ++ [boxed] ∧ newCode.val = code.val ++ emitted := by
      obtain ⟨_, push, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact ⟨raw, [], .unchanged skip, push_ok _ _ _ push, List.append_nil _ |>.symm⟩
    cases requested <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    all_goals obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    all_goals obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    all_goals cases Result.ok_injective run
    all_goals refine ⟨inc, ?_⟩
    all_goals try
      fail_if_success guard_hyp chosen :~ sr.val[i.val]? = some ssa.ValType.I64
      fail_if_success guard_hyp chosen :~ sr.val[i.val]? = some ssa.ValType.F64
      obtain ⟨boxed, emitted, shape, saved, appended⟩ :=
        copied (.inl ⟨(by intro impossible; cases impossible), (by intro impossible; cases impossible)⟩) edit
      exact ⟨_, raw, boxed, emitted, chosen, shape, push_ok _ _ _ resultPush, saved, appended⟩
    all_goals obtain ⟨old, oldRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    all_goals have oldAt := read_row oldRead
    all_goals cases old <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at edit
    all_goals try
      fail_if_success guard_hyp oldAt :~ original.val[i.val]? = some ssa.ValType.Term
      obtain ⟨boxed, emitted, shape, saved, appended⟩ :=
        copied (.inr (by rw [oldAt]; intro impossible; cases impossible)) edit
      exact ⟨_, raw, boxed, emitted, chosen, shape, push_ok _ _ _ resultPush, saved, appended⟩
    · obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, boxed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, passed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      exact ⟨_, raw, _, _, chosen, .integer _ rfl oldAt, push_ok _ _ _ resultPush,
        push_ok _ _ _ passed, push_ok _ _ _ boxed⟩
    · obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, conversion, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, boxed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, passed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      exact ⟨_, raw, _, _, chosen, .float rfl oldAt (float_box_shape conversion), push_ok _ _ _ resultPush,
        push_ok _ _ _ passed, push_ok _ _ _ boxed⟩
  · cases Result.ok_injective run

/-- The wrapper allocates one result slot per worker return in order and
preserves the corresponding boxed return order. -/
inductive BoxResults (sr : Slice ssa.ValType) (original : Types) :
    Nat → List ssa.ValId → List ssa.ValId → List ssa.SsaInstr → Prop where
  | initial : BoxResults sr original 0 [] [] []
  | append {i requested raw boxed emitted worker wrapper code} : BoxResults sr original i worker wrapper code →
      sr.val[i]? = some requested → BoxConversion requested original.val[i]? raw emitted boxed →
      BoxResults sr original (i + 1) (worker ++ [raw]) (wrapper ++ [boxed]) (code ++ emitted)

theorem wrapper_box_results {sr : Slice ssa.ValType} {original types types' : Types}
    {facts known known' : ValFacts} {worker wrapper : Values} {boxes : Instructions}
    (run : opt.dualabi.specialize_loop8 sr original facts 0#usize types known
      (alloc.vec.Vec.with_capacity ssa.ValId sr.len) (alloc.vec.Vec.with_capacity ssa.ValId sr.len)
      (alloc.vec.Vec.new ssa.SsaInstr) = ok (types', known', worker, wrapper, boxes)) :
    BoxResults sr original sr.val.length worker.val wrapper.val boxes.val := by
  unfold opt.dualabi.specialize_loop8 at run
  refine loop_partial _
    (fun (index, _, _, raw, boxed, code) => index.val ≤ sr.val.length ∧
      BoxResults sr original index.val raw.val boxed.val code.val)
    (fun (_, _, raw, boxed, code) => BoxResults sr original sr.val.length raw.val boxed.val code.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨index, _, _, raw, boxed, instrs⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.dualabi.specialize_loop8.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i endOfResults
      cases Result.ok_injective stop
      have indexEq : index.val = sr.val.length := le_antisymm within (by simpa using endOfResults)
      exact indexEq ▸ prior
  · rintro ⟨next, _, _, raw', boxed', instrs'⟩ step
    obtain ⟨inc, _, _, _, _, selected, shape, movedRaw, movedBoxed, movedCode⟩ := box_result_step step
    have changed := add1_ok _ _ inc
    have inside : index.val < sr.val.length := by
      by_contra! beyond
      have stop : ¬ index < sr.len := by simpa using beyond
      simp [opt.dualabi.specialize_loop8.body, stop] at step
    refine ⟨by omega, ?_⟩
    rw [changed, movedRaw, movedBoxed, movedCode]
    exact .append prior selected shape

theorem append_return_boxes {boxes front result : Instructions}
    (run : opt.dualabi.specialize_loop9 front boxes 0#usize = ok result) :
    result.val = front.val ++ boxes.val := by
  unfold opt.dualabi.specialize_loop9 at run
  refine loop_partial _ (fun (current, i) =>
      i.val ≤ boxes.val.length ∧ current.val = front.val ++ boxes.val.take i.val)
    (fun out => out.val = front.val ++ boxes.val) ?_ _ ⟨Nat.zero_le _, by simp⟩ _ run
  rintro ⟨current, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.dualabi.specialize_loop9.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      cases Result.ok_injective stop
      have all : boxes.val.length ≤ i.val := by simpa using beyond
      simpa only [List.take_of_length_le all] using prior
  · rintro ⟨out, j⟩ step
    simp only [opt.dualabi.specialize_loop9.body] at step
    split at step
    · rename_i inside
      obtain ⟨instr, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bound, rfl⟩ := vidx_ok _ _ _ read
      simp only [clone_instr, bind_ok] at step
      obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have index := add1_ok _ _ inc
      refine ⟨by omega, ?_⟩
      rw [push_ok _ _ _ pushed, prior, index, List.take_succ_eq_append_getElem bound, List.append_assoc]
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.DualAbi
