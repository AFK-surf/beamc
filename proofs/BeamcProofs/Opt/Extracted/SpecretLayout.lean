import BeamcProofs.Opt.Extracted.InlineValues
import BeamcProofs.Opt.Extracted.TcoLayout

namespace BeamcProofs.Opt.Extracted.Specret

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

abbrev Functions := alloc.vec.Vec ssa.SsaFunction
abbrev Values := alloc.vec.Vec ssa.ValId
abbrev Instructions := alloc.vec.Vec ssa.SsaInstr
abbrev Blocks := alloc.vec.Vec ssa.SsaBlock

theorem read_row {α : Type} {v : alloc.vec.Vec α} {k : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok x) :
    v.val[k.val]? = some x := by
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

theorem open_row {α : Type} {v : alloc.vec.Vec α} {k : Usize} {x : α} {put}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v k = ok (x, put)) :
    v.val[k.val]? = some x ∧ put = v.set k := by
  obtain ⟨inside, same, rfl⟩ := vidx_mut_ok _ _ _ _ read
  exact ⟨(List.getElem?_eq_getElem inside).trans (congrArg some same.symm), rfl⟩

theorem written_row {α : Type} {v : alloc.vec.Vec α} {i : Usize} {old new : α}
    {put : α → alloc.vec.Vec α}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (old, put)) :
    (put new).val[i.val]? = some new := by
  obtain ⟨row, rfl⟩ := open_row opened
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp row).1]

theorem singleton_values {α : Type} {value : α} {out : alloc.vec.Vec α}
    (run : opt.specret.singleton value = ok out) : out.val = [value] := by
  exact push_ok _ _ _ run

theorem pair_values {α : Type} {first second : α} {out : alloc.vec.Vec α}
    (run : opt.specret.pair first second = ok out) : out.val = [first, second] := by
  unfold opt.specret.pair at run
  obtain ⟨intermediate, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [push_ok _ _ _ run, push_ok _ _ _ pushed]
  rfl

/-- The production worker rewrite follows the actual RPO indices. Every
entry carries the shadow table left by the preceding block. -/
inductive Rewritten (source : ssa.SsaFunction) (si : Usize) (order : alloc.vec.Vec U32)
    (zero one : ssa.ValId) (sentinel : ssa.BlockId) (original : ssa.SsaProgram) (facts : opt.facts.Facts) :
    Usize → ssa.SsaProgram → opt.facts.Facts → Values → Prop where
  | initial : Rewritten source si order zero one sentinel original facts 0#usize original facts (alloc.vec.Vec.new _)
  | next {i j p p' fx fx' shadows shadows' id} :
      Rewritten source si order zero one sentinel original facts i p fx shadows →
      order.val[i.val]? = some id →
      opt.specret.rewrite_chain p fx si source.id (UScalar.cast .Usize id) sentinel zero one shadows =
        ok (p', fx', shadows') →
      i + 1#usize = ok j →
      Rewritten source si order zero one sentinel original facts j p' fx' shadows'

theorem rewrite_in_order {original out : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {source returned : ssa.SsaFunction} {si : Usize} {order : alloc.vec.Vec U32}
    {zero one : ssa.ValId} {sentinel : ssa.BlockId}
    (run : opt.specret.spec_return_loop2 original facts source si order zero one sentinel
      (alloc.vec.Vec.new _) 0#usize = ok (out, updated, returned)) :
    returned = source ∧ ∃ shadows, Rewritten source si order zero one sentinel original facts
      order.len out updated shadows := by
  unfold opt.specret.spec_return_loop2 at run
  refine loop_partial _ (fun (p, fx, sh, i) => i ≤ order.len ∧
    Rewritten source si order zero one sentinel original facts i p fx sh)
    (fun (p, fx, w) => w = source ∧ ∃ sh,
      Rewritten source si order zero one sentinel original facts order.len p fx sh)
    ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨p, fx, sh, i⟩ ⟨bound, prior⟩
  constructor
  · intro result stop
    simp only [opt.specret.spec_return_loop2.body] at stop
    split at stop
    · obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases Result.ok_injective stop
    · rename_i done
      have finish : i = order.len := le_antisymm bound (le_of_not_gt done)
      cases Result.ok_injective stop
      exact ⟨rfl, sh, finish ▸ prior⟩
  · rintro ⟨p', fx', sh', j⟩ advance
    simp only [opt.specret.spec_return_loop2.body] at advance
    split at advance
    · obtain ⟨id, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨k, cast, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨pNext, fxNext, shNext⟩, rewritten, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨next, increment, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have kEq : k = UScalar.cast .Usize id :=
        (Result.ok_injective (by simpa only [lift] using cast)).symm
      subst k
      have nextIndex := add1_ok _ _ increment
      exact ⟨by scalar_tac, .next prior (read_row read) rewritten increment⟩
    · cases Result.ok_injective advance

/-- Parameter locations for the wrapper are allocated in the order of
its original entry parameters, with the original representation. -/
inductive ParameterCopies (wi : Usize) (types : alloc.vec.Vec ssa.ValType) (params : Values)
    (before : Functions) (facts : opt.facts.Facts) : Usize → Functions → opt.facts.Facts → Values → Prop where
  | initial : ParameterCopies wi types params before facts 0#usize before facts (alloc.vec.Vec.with_capacity _ params.len)
  | next {i j fs fs' fx fx' qs qs' old fresh type inferred f f'} :
      ParameterCopies wi types params before facts i fs fx qs →
      params.val[i.val]? = some old →
      types.val[old.val]? = some type →
      opt.facts.Facts.val fx wi old = ok inferred →
      fs.val[wi.val]? = some f →
      opt.rewrite.new_val f fx wi type inferred = ok (fresh, f', fx') →
      fs' = fs.set wi f' → qs'.val = qs.val ++ [fresh] →
      i + 1#usize = ok j → ParameterCopies wi types params before facts j fs' fx' qs'

theorem copy_parameters {wi : Usize} {types : alloc.vec.Vec ssa.ValType} {params : Values}
    {before after : Functions} {facts updated : opt.facts.Facts} {args : Values}
    (run : opt.specret.spec_return_loop3 before facts wi types params (alloc.vec.Vec.with_capacity _ params.len)
      0#usize = ok (after, updated, args)) :
    ParameterCopies wi types params before facts params.len after updated args := by
  unfold opt.specret.spec_return_loop3 at run
  refine loop_partial _ (fun (fs, fx, qs, i) => i ≤ params.len ∧
    ParameterCopies wi types params before facts i fs fx qs)
    (fun (fs, fx, qs) => ParameterCopies wi types params before facts params.len fs fx qs)
    ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨fs, fx, qs, i⟩ ⟨bound, prior⟩
  constructor
  · intro result stop
    simp only [opt.specret.spec_return_loop3.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i done
      have finish : i = params.len := le_antisymm bound (le_of_not_gt done)
      cases Result.ok_injective stop
      exact finish ▸ prior
  · rintro ⟨fs', fx', qs', j⟩ advance
    simp only [opt.specret.spec_return_loop3.body] at advance
    split at advance
    · obtain ⟨old, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨index, cast, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨ty, typeRow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨inferred, fact, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨f, put⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨fresh, f', fxNext⟩, allocated, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨qsNext, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨next, increment, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨row, rfl⟩ := open_row opened
      have eq : index = UScalar.cast .Usize old :=
        (Result.ok_injective (by simpa only [lift] using cast)).symm
      have value : index.val = old.val := by simp [eq]
      have nextIndex := add1_ok _ _ increment
      exact ⟨by scalar_tac, .next prior (read_row read) (by simpa only [value] using read_row typeRow)
        fact row allocated rfl (push_ok _ _ _ pushed) increment⟩
    · cases Result.ok_injective advance

end BeamcProofs.Opt.Extracted.Specret
