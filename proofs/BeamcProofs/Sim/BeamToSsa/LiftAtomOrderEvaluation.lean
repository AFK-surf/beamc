import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering

open Aeneas Aeneas.Std Result BeamcCore.Lift
open BeamcProofs.Ssa (spec_iff_ok deref_val)

-- Reuse a kernel-checked bounded prefix comparison in every merge pass.
-- The extracted loop is proved equivalent for all byte slices.
private def comparePrefix : Nat → List U8 → List U8 → I32
  | n + 1, a :: restA, b :: restB =>
    if a < b then (-1)#i32 else if b < a then 1#i32 else comparePrefix n restA restB
  | _, _, _ => 0#i32

private theorem compareLoopStopped (a b : Slice U8) (n i : Usize) (res : I32)
    (nonzero : res ≠ 0#i32) :
    ssa.atoms.cmp_bytes_loop a b n i res = ok res := by
  unfold ssa.atoms.cmp_bytes_loop
  conv_lhs => rw [loop.eq_1]
  by_cases inside : i < n <;>
    simp [ssa.atoms.cmp_bytes_loop.body, inside, nonzero, bind_ok]

private theorem compareLoop (a b : Slice U8) (n i : Usize)
    (fitsA : n.val ≤ a.val.length) (fitsB : n.val ≤ b.val.length) :
    ssa.atoms.cmp_bytes_loop a b n i 0#i32 =
      ok (comparePrefix (n.val - i.val) (a.val.drop i.val) (b.val.drop i.val)) := by
  by_cases inside : i < n
  · have iLt : i.val < n.val := inside
    have aLt : i.val < a.val.length := Nat.lt_of_lt_of_le iLt fitsA
    have bLt : i.val < b.val.length := Nat.lt_of_lt_of_le iLt fitsB
    have readA : a.index_usize i = ok a.val[i.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem aLt]
    have readB : b.index_usize i = ok b.val[i.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem bLt]
    have fits : i.val + (1#usize).val ≤ UScalar.max .Usize := by scalar_tac
    obtain ⟨j, added, jVal⟩ := (spec_iff_ok _ _).mp (UScalar.add_spec (x := i) (y := 1#usize) fits)
    have next : j.val = i.val + 1 := by simpa using jVal
    have remaining : n.val - i.val = (n.val - j.val) + 1 := by omega
    unfold ssa.atoms.cmp_bytes_loop
    conv_lhs => rw [loop.eq_1]
    simp only [ssa.atoms.cmp_bytes_loop.body, ite_eq_left inside, readA, readB, bind_ok]
    rw [List.drop_eq_getElem_cons aLt, List.drop_eq_getElem_cons bLt, remaining]
    simp only [comparePrefix]
    by_cases earlier : a.val[i.val] < b.val[i.val]
    · simp only [earlier, ite_true, bind_ok, added]
      exact compareLoopStopped a b n j _ (by decide)
    · by_cases later : b.val[i.val] < a.val[i.val]
      · simp only [earlier, later, ite_false, ite_true, bind_ok, added]
        exact compareLoopStopped a b n j _ (by decide)
      · simp only [earlier, later, ite_false, ite_true, bind_ok, added]
        rw [← next]
        exact compareLoop a b n j fitsA fitsB
  · have empty : n.val - i.val = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt inside)
    unfold ssa.atoms.cmp_bytes_loop
    conv_lhs => rw [loop.eq_1]
    simp [ssa.atoms.cmp_bytes_loop.body, inside, bind_ok, empty, comparePrefix]
termination_by n.val - i.val
decreasing_by omega

namespace AtomComparison

attribute [scoped cbv_opaque] ssa.atoms.cmp_bytes

@[scoped cbv_eval] private theorem compareBytes (a b : Slice U8) :
    ssa.atoms.cmp_bytes a b =
      let res := comparePrefix (min a.val.length b.val.length) a.val b.val
      if res != 0#i32 then ok res else
        if a.val.length < b.val.length then ok (-1)#i32 else
        if b.val.length < a.val.length then ok 1#i32 else ok 0#i32 := by
  unfold ssa.atoms.cmp_bytes
  by_cases earlier : a.len < b.len
  · have h : a.val.length < b.val.length := by simpa using earlier
    simp only [ite_eq_left earlier, bind_ok]
    rw [compareLoop a b a.len 0#usize (by simp) (by simpa using h.le)]
    simp [h, Nat.min_eq_left h.le, bind_ok]
  · have h : b.val.length ≤ a.val.length := by simpa using Nat.le_of_not_gt earlier
    simp only [ite_eq_right earlier, bind_ok]
    rw [compareLoop a b b.len 0#usize (by simpa using h) (by simp)]
    simp [h, bind_ok, Nat.not_lt.mpr h]

attribute [scoped cbv_opaque] alloc.vec.Vec.deref

@[scoped cbv_eval] private theorem derefSlice (v : alloc.vec.Vec α) :
    v.deref = v.slice := Slice.ext _ _ (deref_val v)

-- Match the literal-list case directly, with a definitional equality proof.
-- The default evaluator still handles nonliteral indices and lists.
open Lean Meta

scoped cbv_simproc cbv_eval readLiteralList (@GetElem?.getElem? (List _) Nat _ _ _ _ _) := fun e => do
  let_expr GetElem?.getElem? _ _ α _ _ xs n := e | return .rfl
  let some items := Tactic.Cbv.getListLitElems xs | return .rfl
  let some index := Sym.getNatValue? n | return .rfl
  let .succ u ← Sym.getLevel α | return .rfl
  let result ←
    if h : index < items.size then
      Sym.share (mkApp2 (mkConst ``Option.some [u]) α items[index])
    else
      Sym.share (mkApp (mkConst ``Option.none [u]) α)
  return .step result (← Sym.mkEqRefl result)

scoped cbv_simproc cbv_eval setLiteralList (List.set _ _ _) := fun e => do
  let_expr List.set α xs n value := e | return .rfl
  let some items := Tactic.Cbv.getListLitElems xs | return .rfl
  let some index := Sym.getNatValue? n | return .rfl
  if h : index < items.size then
    let result ← Sym.share (← mkListLit α (items.set index value h).toList)
    return .step result (← Sym.mkEqRefl result)
  else
    return .rfl

scoped cbv_simproc cbv_eval literalListLength (List.length _) := fun e => do
  let_expr List.length _ xs := e | return .rfl
  let some items := Tactic.Cbv.getListLitElems xs | return .rfl
  let result ← Sym.share (mkNatLit items.size)
  return .step result (← Sym.mkEqRefl result)

end AtomComparison


/-- Once two buffers have equal length, copying from index zero returns the
source slice. The indexed invariant also covers resuming a copy. -/
theorem copyBuffer (src : alloc.vec.Vec U32) (dst : Slice U32) (n k : Usize)
    (srcLen : src.val.length = n.val) (dstLen : dst.val.length = n.val)
    (copied : ∀ i < k.val, dst.val[i]? = src.val[i]?) :
    ssa.atoms.sort_by_name_loop0_loop1 dst n src k = ok src.deref := by
  unfold ssa.atoms.sort_by_name_loop0_loop1
  conv_lhs => rw [loop.eq_1]
  by_cases inside : k < n
  · have kLt : k.val < n.val := inside
    have srcIn : k.val < src.val.length := by omega
    have dstIn : k.val < dst.val.length := by omega
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) src k =
        ok src.val[k.val] := by
      simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem srcIn]
    obtain ⟨out, written, outSet⟩ := (spec_iff_ok _ _).mp
      (Slice.update_spec dst k src.val[k.val] dstIn)
    have outList : out.val = dst.val.set k.val src.val[k.val] := by
      rw [outSet]
      exact Slice.set_val_eq dst k _
    have outLen : out.val.length = n.val := by simp [outList, dstLen]
    have fits : k.val + (1#usize).val ≤ UScalar.max .Usize := by scalar_tac
    obtain ⟨next, advanced, nextVal⟩ := (spec_iff_ok _ _).mp
      (UScalar.add_spec (x := k) (y := 1#usize) fits)
    have nextEq : next.val = k.val + 1 := by simpa using nextVal
    simp only [ssa.atoms.sort_by_name_loop0_loop1.body, ite_eq_left inside, read, written, advanced,
      bind_ok]
    apply copyBuffer src out n next srcLen outLen
    intro i iLt
    rw [outList]
    by_cases same : k.val = i
    · subst i
      rw [List.getElem?_set_self dstIn, List.getElem?_eq_getElem srcIn]
    · rw [List.getElem?_set_ne same]
      exact copied i (by omega)
  · have reached : n.val ≤ k.val := Nat.le_of_not_gt inside
    have same : dst = src.deref := by
      apply Slice.ext
      rw [deref_val]
      apply List.ext_getElem?
      intro i
      by_cases idx : i < n.val
      · exact copied i (by omega)
      · rw [List.getElem?_eq_none (by omega)]
        rw [List.getElem?_eq_none (by omega)]
    simp [ssa.atoms.sort_by_name_loop0_loop1.body, inside, bind_ok, same]
termination_by n.val - k.val
decreasing_by omega

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering
