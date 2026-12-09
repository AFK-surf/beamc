/-
The stamp set of `lower_rt::stackmap_check`: `v` is a member iff `mark[v] = tag`.
Insertion / removal keep the member and GC-member counts equal to the cardinalities
of the corresponding finite sets.
-/
import BeamcCore.LowerRt.StackMap
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.Nothrow.Summary
import BeamcProofs.Opt.EscapeCommon
import Mathlib.Data.Finset.Card

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)

abbrev LC := lower_rt.stackmap_check.LiveCheck

/-- Value types traced by the GC (`gc_root_kind` is `Some`). -/
def gcType : ssa.ValType → Bool
  | .Term => true
  | .RawHeapPtr => true
  | .I64 => false
  | .F64 => false
  | .Bool => false

theorem is_gc_type_eq (t : ssa.ValType) :
    lower_rt.stackmap_check.is_gc_type t = ok (gcType t) := by
  cases t <;> rfl

/-- `v` is a GC-traced value of `f`. -/
def GcVal (f : ssa.SsaFunction) (v : Nat) : Prop :=
  ∃ h : v < f.val_types.val.length, gcType f.val_types.val[v] = true

instance (f : ssa.SsaFunction) : DecidablePred (GcVal f) := fun v => by
  unfold GcVal; infer_instance

/-- `v` is in the current set. -/
def Mem (st : LC) (v : Nat) : Prop := st.mark.val[v]? = some st.tag

instance (st : LC) : DecidablePred (Mem st) := fun v => by
  unfold Mem; infer_instance

def members (st : LC) : Finset Nat := (Finset.range st.mark.val.length).filter (Mem st)

theorem mem_members {st : LC} {v : Nat} : v ∈ members st ↔ Mem st v := by
  rw [members, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra out
  have none : st.mark.val[v]? = none := List.getElem?_eq_none (by omega)
  rw [Mem, none] at h
  cases h

/-- The checker state invariant: stamps cover the value table, the tag is non-zero, and the
two counters are the cardinalities of the set and of its GC-traced part. -/
structure Inv (f : ssa.SsaFunction) (st : LC) : Prop where
  len : st.mark.val.length = f.val_types.val.length
  tag : st.tag.val ≠ 0
  live : st.n_live.val = (members st).card
  gc : st.n_gc.val = ((members st).filter (GcVal f)).card
  /-- No stamp exceeds the current tag (later blocks get fresh, larger tags). -/
  marks : ∀ j (h : j < st.mark.val.length), st.mark.val[j].val ≤ st.tag.val

theorem marks_set {m : List U32} {j : Nat} {x : U32} {t : Nat}
    (all : ∀ k (h : k < m.length), m[k].val ≤ t) (hx : x.val ≤ t) :
    ∀ k (h : k < (m.set j x).length), (m.set j x)[k].val ≤ t := by
  intro k h
  rw [List.getElem_set]
  split
  · exact hx
  · exact all k (by simpa using h)

theorem usub_ok {x y z : Usize} (h : x - y = ok z) : z.val = x.val - y.val ∧ y.val ≤ x.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this
  omega

private theorem members_set_tag {st : LC} {v : Usize} (inside : v.val < st.mark.val.length)
    (fresh : ¬ Mem st v.val) (m : alloc.vec.Vec U32) (hm : m = st.mark.set v st.tag) (a b : Usize) :
    members ({ mark := m, tag := st.tag, n_live := a, n_gc := b } : LC) = insert v.val (members st) := by
  subst hm
  ext u
  rw [mem_members, Finset.mem_insert, mem_members]
  unfold Mem
  simp only [alloc.vec.Vec.set_val_eq]
  by_cases same : u = v.val
  · subst same; simp [List.getElem?_set_self inside]
  · simp [List.getElem?_set_ne (Ne.symm same), same]

private theorem members_set_zero {st : LC} {v : Usize} (tag : st.tag.val ≠ 0)
    (m : alloc.vec.Vec U32) (hm : m = st.mark.set v 0#u32) (a b : Usize) :
    members ({ mark := m, tag := st.tag, n_live := a, n_gc := b } : LC) = (members st).erase v.val := by
  subst hm
  ext u
  rw [mem_members, Finset.mem_erase, mem_members]
  unfold Mem
  simp only [alloc.vec.Vec.set_val_eq]
  by_cases same : u = v.val
  · subst same
    by_cases inside : v.val < st.mark.val.length
    · simp only [List.getElem?_set_self inside, ne_eq, not_true_eq_false, false_and,
        iff_false, Option.some.injEq]
      intro h
      exact tag (by rw [← h]; rfl)
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp
  · simp [List.getElem?_set_ne (Ne.symm same), same]

/-- `lc_insert`: the set grows by `v`, the invariant is kept, the tag is unchanged. -/
theorem lc_insert_spec {f : ssa.SsaFunction} {st st' : LC} {v : ssa.ValId}
    (inv : Inv f st) (run : lower_rt.stackmap_check.lc_insert st f v = ok st') :
    Inv f st' ∧ st'.tag = st.tag ∧ members st' = insert v.val (members st) := by
  unfold lower_rt.stackmap_check.lc_insert at run
  simp only [lift, bind_ok] at run
  have hiv : (UScalar.cast .Usize v).val = v.val := BeamcProofs.Ssa.cast_usize v
  generalize UScalar.cast .Usize v = i at run hiv
  rw [← hiv]
  rw [bind_eq_ok] at run
  obtain ⟨cur, read, run⟩ := run
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  by_cases present : st.mark.val[i.val] = st.tag
  · simp only [present, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    cases Result.ok_injective run
    refine ⟨inv, rfl, ?_⟩
    have : i.val ∈ members st :=
      mem_members.2 (by unfold Mem; rw [List.getElem?_eq_getElem inside, present])
    exact (Finset.insert_eq_of_mem this).symm
  · have ne : (st.mark.val[i.val] != st.tag) = true := by simpa using present
    simp only [ne, ↓reduceIte] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨old, back⟩, hm, run⟩ := run
    obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ hm
    replace run : (do
        let i2 ← st.n_live + 1#usize
        let vt ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) f.val_types i
        let b ← lower_rt.stackmap_check.is_gc_type vt
        if b = true then do
            let i3 ← st.n_gc + 1#usize
            ok ({ mark := st.mark.set i st.tag, tag := st.tag, n_live := i2, n_gc := i3 } : LC)
          else ok ({ mark := st.mark.set i st.tag, tag := st.tag, n_live := i2, n_gc := st.n_gc } : LC)) =
        ok st' := run
    rw [bind_eq_ok] at run
    obtain ⟨live, liveAdd, run⟩ := run
    have liveVal := add1_ok _ _ liveAdd
    rw [bind_eq_ok] at run
    obtain ⟨ty, readTy, run⟩ := run
    obtain ⟨insideTy, rfl⟩ := vidx_ok _ _ _ readTy
    rw [is_gc_type_eq, bind_ok] at run
    have fresh : ¬ Mem st i.val := by
      unfold Mem; rw [List.getElem?_eq_getElem inside]; simpa using present
    have notIn : i.val ∉ members st := fun h => fresh (mem_members.1 h)
    have grow := members_set_tag inside fresh _ rfl
    have gcIff : GcVal f i.val ↔ gcType f.val_types.val[i.val] = true :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨insideTy, h⟩⟩
    split at run
    · rename_i isGc
      rw [bind_eq_ok] at run
      obtain ⟨gcN, gcAdd, run⟩ := run
      have gcVal := add1_ok _ _ gcAdd
      cases Result.ok_injective run
      refine ⟨⟨?_, inv.tag, ?_, ?_, ?_⟩, rfl, grow _ _⟩
      · simp [alloc.vec.Vec.set_val_eq, inv.len]
      · rw [liveVal, inv.live, grow, Finset.card_insert_of_notMem notIn]
      · rw [gcVal, inv.gc, grow, Finset.filter_insert, if_pos (gcIff.2 isGc),
          Finset.card_insert_of_notMem (fun h => notIn (Finset.mem_of_mem_filter _ h))]
      · simpa [alloc.vec.Vec.set_val_eq] using marks_set inv.marks (le_refl _)
    · rename_i notGc
      cases Result.ok_injective run
      refine ⟨⟨?_, inv.tag, ?_, ?_, ?_⟩, rfl, grow _ _⟩
      · simp [alloc.vec.Vec.set_val_eq, inv.len]
      · rw [liveVal, inv.live, grow, Finset.card_insert_of_notMem notIn]
      · rw [inv.gc, grow, Finset.filter_insert, if_neg (fun h => notGc (gcIff.1 h))]
      · simpa [alloc.vec.Vec.set_val_eq] using marks_set inv.marks (le_refl _)

/-- `lc_remove`: the set shrinks by `v`, the invariant is kept, the tag is unchanged. -/
theorem lc_remove_spec {f : ssa.SsaFunction} {st st' : LC} {v : ssa.ValId}
    (inv : Inv f st) (run : lower_rt.stackmap_check.lc_remove st f v = ok st') :
    Inv f st' ∧ st'.tag = st.tag ∧ members st' = (members st).erase v.val := by
  unfold lower_rt.stackmap_check.lc_remove at run
  simp only [lift, bind_ok] at run
  have hiv : (UScalar.cast .Usize v).val = v.val := BeamcProofs.Ssa.cast_usize v
  generalize UScalar.cast .Usize v = i at run hiv
  rw [← hiv]
  rw [bind_eq_ok] at run
  obtain ⟨cur, read, run⟩ := run
  obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
  by_cases present : st.mark.val[i.val] = st.tag
  · simp only [present, ↓reduceIte] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨old, back⟩, hm, run⟩ := run
    obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ hm
    replace run : (do
        let i2 ← st.n_live - 1#usize
        let vt ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) f.val_types i
        let b ← lower_rt.stackmap_check.is_gc_type vt
        if b = true then do
            let i3 ← st.n_gc - 1#usize
            ok ({ mark := st.mark.set i 0#u32, tag := st.tag, n_live := i2, n_gc := i3 } : LC)
          else ok ({ mark := st.mark.set i 0#u32, tag := st.tag, n_live := i2, n_gc := st.n_gc } : LC)) =
        ok st' := run
    rw [bind_eq_ok] at run
    obtain ⟨live, liveSub, run⟩ := run
    have liveVal := usub_ok liveSub
    rw [bind_eq_ok] at run
    obtain ⟨ty, readTy, run⟩ := run
    obtain ⟨insideTy, rfl⟩ := vidx_ok _ _ _ readTy
    rw [is_gc_type_eq, bind_ok] at run
    have isIn : i.val ∈ members st :=
      mem_members.2 (by unfold Mem; rw [List.getElem?_eq_getElem inside, present])
    have shrink := members_set_zero (st := st) (v := i) inv.tag _ rfl
    have gcIff : GcVal f i.val ↔ gcType f.val_types.val[i.val] = true :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨insideTy, h⟩⟩
    split at run
    · rename_i isGc
      rw [bind_eq_ok] at run
      obtain ⟨gcN, gcSub, run⟩ := run
      have gcVal := usub_ok gcSub
      cases Result.ok_injective run
      refine ⟨⟨?_, inv.tag, ?_, ?_, ?_⟩, rfl, shrink _ _⟩
      · simp [alloc.vec.Vec.set_val_eq, inv.len]
      · rw [liveVal.1, inv.live, shrink, Finset.card_erase_of_mem isIn]; rfl
      · rw [gcVal.1, inv.gc, shrink, Finset.filter_erase,
          Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨isIn, gcIff.2 isGc⟩)]; rfl
      · simpa [alloc.vec.Vec.set_val_eq] using marks_set inv.marks (by simp)
    · rename_i notGc
      cases Result.ok_injective run
      refine ⟨⟨?_, inv.tag, ?_, ?_, ?_⟩, rfl, shrink _ _⟩
      · simp [alloc.vec.Vec.set_val_eq, inv.len]
      · rw [liveVal.1, inv.live, shrink, Finset.card_erase_of_mem isIn]; rfl
      · rw [inv.gc, shrink, Finset.filter_erase,
          Finset.erase_eq_of_notMem (fun h => notGc (gcIff.1 (Finset.mem_filter.1 h).2))]
      · simpa [alloc.vec.Vec.set_val_eq] using marks_set inv.marks (by simp)
  · simp only [present, ↓reduceIte] at run
    cases Result.ok_injective run
    refine ⟨inv, rfl, ?_⟩
    have notIn : i.val ∉ members st := fun h => by
      have := mem_members.1 h
      unfold Mem at this
      rw [List.getElem?_eq_getElem inside] at this
      exact present (Option.some.inj this)
    exact (Finset.erase_eq_of_notMem notIn).symm

end BeamcProofs.Sim.SsaToMach.StackMapCheck
