import BeamcProofs.CertCheck.Eval

/-!
# Evaluating the checker on vectors kept as lists (R10, evaluation support; P1)

`Vec.from l h` and `Slice.from l h` store `l` as a length-indexed list, and every read converts it back: unfolded, a
read of the arena's nodes costs `cbv` the square of their number. These rules (scoped to this namespace) keep both
folded, so that a read is one of `l`. They do not depend on the program.
-/

namespace BeamcProofs.CertCheck.VecFold

open Aeneas Aeneas.Std Result

@[scoped cbv_eval] theorem sliceVal {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    Slice.val (Slice.from l h) = l := by simp

@[scoped cbv_eval] theorem vecVal {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    alloc.vec.Vec.val (alloc.vec.Vec.from l h) = l := alloc.vec.Vec.from_val l h

@[scoped cbv_eval] theorem vecSlice {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    alloc.vec.Vec.slice (alloc.vec.Vec.from l h) = Slice.from l h := rfl

/-- `Slice.to_vec` wraps the cloned slice. -/
@[scoped cbv_eval] theorem vecMk {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    alloc.vec.Vec.mk (Slice.from l h) = alloc.vec.Vec.from l h := rfl

/-- The element at `i`, as `Vec.index_usize` reads it. -/
def pick {α : Type} (l : List α) (i : Nat) : Result α :=
  match l[i]? with
  | none => fail .arrayOutOfBounds
  | some x => ok x

@[scoped cbv_eval] theorem vecIndex {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Std.Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.from l h) i = pick l i.val := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize pick
  have e : (alloc.vec.Vec.from l h)[i.val]? = (alloc.vec.Vec.from l h).val[i.val]? := rfl
  rw [e, alloc.vec.Vec.from_val]
  cases l[i.val]? <;> rfl

@[scoped cbv_eval] theorem vecIndexMut {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Std.Usize) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.from l h) i =
      Aeneas.Std.bind (pick l i.val) fun x =>
        ok (x, fun o => alloc.vec.Vec.from (l.set i.val o) (by rw [List.length_set]; exact h)) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  rw [← alloc.vec.Vec.index_slice_index, vecIndex]
  change Aeneas.Std.bind _ _ = _
  apply congrArg (Aeneas.Std.bind (pick l i.val))
  funext x
  apply congrArg (fun set : α → alloc.vec.Vec α => ok (x, set))
  funext o
  apply alloc.vec.Vec.ext
  simp

open Lean Meta in
/-- The value `f p`, `p` its last argument and a proof: `p` as an auxiliary lemma of the hypotheses it uses. -/
private def shortProof (e : Expr) : Sym.Simp.SimpM Sym.Simp.Result := do
  let .app f p := e | return .rfl
  if p.getAppFn.isConst && p.getAppArgs.all (·.isFVar) then return .rfl
  let q ← mkAuxTheorem (← inferType f).bindingDomain! p
  return .step (.app f q) (← mkEqRefl e)

/-! A value's bound is proved from the terms it was computed from, and `cbv` keeps that proof as it stands: every node
id would carry the arena it was read off, and that arena the ids before it. On a 32-bit host, where a cast from `usize`
to `u32` keeps its argument's proof, this does not end within the limit. The bounds are made lemmas as they appear. -/

scoped cbv_simproc cbv_eval shortFin (Fin.mk _ _) := shortProof
scoped cbv_simproc cbv_eval shortVec (alloc.vec.Vec.from _ _) := shortProof
scoped cbv_simproc cbv_eval shortSlice (Slice.from _ _) := shortProof

attribute [scoped cbv_opaque] alloc.vec.Vec.from Slice.from

end BeamcProofs.CertCheck.VecFold
