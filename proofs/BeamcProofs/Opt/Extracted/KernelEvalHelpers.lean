/-
  Shared pure-Lean kernel evaluation helper lemmas (`0 cbv`, `0 native_decide`, `0 sorry`)
  for small concrete Aeneas `Vec`/`Slice`/scalar/pair steps in kernel witness modules
  (`BsmVerifyWitness`, `UnboxFloatsWitness`).
-/
import BeamcProofs.Ssa.VerifyBuildSegments

namespace BeamcProofs.Opt.Extracted.KernelEval

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt

theorem h_len0 {α : Type} : ([] : List α).length ≤ Usize.max := by scalar_tac
theorem h_len1 {α : Type} (a : α) : [a].length ≤ Usize.max := by scalar_tac
theorem h_len2 {α : Type} (a b : α) : [a, b].length ≤ Usize.max := by scalar_tac
theorem h_len3 {α : Type} (a b c : α) : [a, b, c].length ≤ Usize.max := by scalar_tac
theorem h_len4 {α : Type} (a b c d : α) : [a, b, c, d].length ≤ Usize.max := by scalar_tac

theorem k_prod_cases {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    uncurry f (a, b) = f a b := rfl

theorem k_vec_new {α : Type} :
    alloc.vec.Vec.new α = alloc.vec.Vec.from ([] : List α) h_len0 := by
  apply alloc.vec.Vec.ext; rfl

theorem k_vec_with_capacity {α : Type} (n : Usize) :
    alloc.vec.Vec.with_capacity α n = alloc.vec.Vec.from ([] : List α) h_len0 := by
  apply alloc.vec.Vec.ext; rfl

theorem k_vec_cap {α : Type} (n : Usize) :
    alloc.vec.Vec.with_capacity α n = alloc.vec.Vec.from ([] : List α) h_len0 :=
  k_vec_with_capacity n

theorem k_vec_is_empty_cons {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    alloc.vec.Vec.is_empty (alloc.vec.Vec.from (a :: l) h) = ok false := by
  simp [alloc.vec.Vec.is_empty]

theorem k_vec_len0 {α : Type} (h : ([] : List α).length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from ([] : List α) h) = 0#usize := by
  apply UScalar.eq_of_val_eq; rfl

theorem k_vec_len1 {α : Type} (a : α) (h : [a].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a] h) = 1#usize := by
  apply UScalar.eq_of_val_eq; rfl

theorem k_vec_len2 {α : Type} (a b : α) (h : [a, b].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b] h) = 2#usize := by
  apply UScalar.eq_of_val_eq; rfl

theorem k_vec_len3 {α : Type} (a b c : α) (h : [a, b, c].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b, c] h) = 3#usize := by
  apply UScalar.eq_of_val_eq; rfl

theorem k_vec_len4 {α : Type} (a b c d : α) (h : [a, b, c, d].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a, b, c, d] h) = 4#usize := by
  apply UScalar.eq_of_val_eq; rfl

theorem k_vec_push {α : Type} (l : List α) (h : l.length ≤ Usize.max) (x : α)
    (h' : (l ++ [x]).length ≤ Usize.max) :
    alloc.vec.Vec.push (alloc.vec.Vec.from l h) x = ok (alloc.vec.Vec.from (l ++ [x]) h') := by
  have hlt : l.length < Usize.max := by simp at h'; omega
  have hs := alloc.vec.Vec.push_spec (alloc.vec.Vec.from l h) x (by simpa using hlt)
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa using hval

theorem k_vec_push0 {α : Type} (h : ([] : List α).length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from ([] : List α) h) x =
      ok (alloc.vec.Vec.from [x] (h_len1 x)) :=
  k_vec_push [] h x (h_len1 x)

theorem k_vec_push1 {α : Type} (a : α) (h : [a].length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a] h) x =
      ok (alloc.vec.Vec.from [a, x] (h_len2 a x)) :=
  k_vec_push [a] h x (h_len2 a x)

theorem k_vec_push2 {α : Type} (a b : α) (h : [a, b].length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a, b] h) x =
      ok (alloc.vec.Vec.from [a, b, x] (h_len3 a b x)) :=
  k_vec_push [a, b] h x (h_len3 a b x)

theorem k_vec_push3 {α : Type} (a b c : α) (h : [a, b, c].length ≤ Usize.max) (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [a, b, c] h) x =
      ok (alloc.vec.Vec.from [a, b, c, x] (h_len4 a b c x)) :=
  k_vec_push [a, b, c] h x (h_len4 a b c x)

theorem k_vec_idx {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Usize)
    (n : Nat) (hn : i.val = n) (hi : n < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.from l h) i =
      ok (l[n]'hi) := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, hn, List.getElem?_eq_getElem hi]

theorem k_vec_idx0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: l) h) 0#usize = ok a :=
  k_vec_idx (a :: l) h 0#usize 0 rfl (by simp)

theorem k_vec_idx1 {α : Type} (a b : α) (l : List α) (h : (a :: b :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: l) h) 1#usize = ok b :=
  k_vec_idx (a :: b :: l) h 1#usize 1 rfl (by simp)

theorem k_vec_idx2 {α : Type} (a b c : α) (l : List α) (h : (a :: b :: c :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: l) h) 2#usize = ok c :=
  k_vec_idx (a :: b :: c :: l) h 2#usize 2 rfl (by simp)

theorem k_vec_idx3 {α : Type} (a b c d : α) (l : List α)
    (h : (a :: b :: c :: d :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: d :: l) h) 3#usize = ok d :=
  k_vec_idx (a :: b :: c :: d :: l) h 3#usize 3 rfl (by simp)

theorem k_vec_idx_mut {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Usize)
    (n : Nat) (hn : i.val = n) (hi : n < l.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.from l h) i =
      ok (l[n]'hi, fun x => alloc.vec.Vec.from (l.set n x) (by simpa using h)) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  have hget : (alloc.vec.Vec.from l h)[i.val]? = some (l[n]'hi) := by
    simp [hn, List.getElem?_eq_getElem hi]
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hget]
  funext x; apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.set_val_eq, hn]

theorem k_vec_idx_mut0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: l) h) 0#usize =
      ok (a, fun x => alloc.vec.Vec.from (x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a :: l) h 0#usize 0 rfl (by simp)

theorem k_vec_idx_mut1 {α : Type} (a b : α) (l : List α) (h : (a :: b :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: l) h) 1#usize =
      ok (b, fun x => alloc.vec.Vec.from (a :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a :: b :: l) h 1#usize 1 rfl (by simp)

theorem k_vec_idx_mut2 {α : Type} (a b c : α) (l : List α)
    (h : (a :: b :: c :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a :: b :: c :: l) h) 2#usize =
      ok (c, fun x => alloc.vec.Vec.from (a :: b :: x :: l) (by simpa using h)) :=
  k_vec_idx_mut (a :: b :: c :: l) h 2#usize 2 rfl (by simp)

theorem k_vec_resize {α : Type} (inst : core.clone.Clone α) (n : Usize) (v : α)
    (hclone : inst.clone v = ok v)
    (h : (List.replicate n.val v).length ≤ Usize.max) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) h) := by
  have hs := alloc.vec.Vec.resize_spec inst (alloc.vec.Vec.new α) n v hclone
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa [List.resize] using hval

theorem k_vec_resize_zero {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α) (x : α)
    (hclone : inst.clone x = ok x) :
    alloc.vec.Vec.resize inst v 0#usize x =
      ok (alloc.vec.Vec.from ([] : List α) h_len0) := by
  have hs := alloc.vec.Vec.resize_spec inst v 0#usize x hclone
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa [List.resize] using hval

theorem k_vec_resize_one {α : Type} (inst : core.clone.Clone α)
    (h : ([] : List α).length ≤ Usize.max) (x : α) (hclone : inst.clone x = ok x) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.from ([] : List α) h) 1#usize x =
      ok (alloc.vec.Vec.from [x] (h_len1 x)) := by
  have hs := alloc.vec.Vec.resize_spec inst (alloc.vec.Vec.from ([] : List α) h) 1#usize x hclone
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hs
  rw [hout]; congr 1; apply alloc.vec.Vec.ext; simpa [List.resize] using hval

theorem k_vec_resize0 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 0#usize v =
      ok (alloc.vec.Vec.from ([] : List α) h_len0) :=
  k_vec_resize inst 0#usize v hclone h_len0

theorem k_vec_resize1 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 1#usize v =
      ok (alloc.vec.Vec.from [v] (h_len1 v)) :=
  k_vec_resize inst 1#usize v hclone (h_len1 v)

theorem k_vec_resize2 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 2#usize v =
      ok (alloc.vec.Vec.from [v, v] (h_len2 v v)) :=
  k_vec_resize inst 2#usize v hclone (h_len2 v v)

theorem k_vec_resize3 {α : Type} (inst : core.clone.Clone α) (v : α)
    (hclone : inst.clone v = ok v) :
    alloc.vec.Vec.resize inst (alloc.vec.Vec.new α) 3#usize v =
      ok (alloc.vec.Vec.from [v, v, v] (h_len3 v v v)) :=
  k_vec_resize inst 3#usize v hclone (h_len3 v v v)

theorem k_vec_resize_u32 (n : Usize) (v : U32)
    (h : (List.replicate n.val v).length ≤ Usize.max) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) h) :=
  k_vec_resize core.clone.CloneU32 n v rfl h

theorem k_vec_resize_i64 (n : Usize) (v : I64)
    (h : (List.replicate n.val v).length ≤ Usize.max) :
    alloc.vec.Vec.resize core.clone.CloneI64 (alloc.vec.Vec.new I64) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) h) :=
  k_vec_resize core.clone.CloneI64 n v rfl h

theorem k_vec_resize_bool (n : Usize) (v : Bool)
    (h : (List.replicate n.val v).length ≤ Usize.max) :
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) n v =
      ok (alloc.vec.Vec.from (List.replicate n.val v) h) :=
  k_vec_resize core.clone.CloneBool n v rfl h

theorem k_vec_deref {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    alloc.vec.Vec.deref (alloc.vec.Vec.from l h) = Slice.from l h := by
  simp [alloc.vec.Vec.deref]

theorem k_vec_deref_mut {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    alloc.vec.Vec.deref_mut (alloc.vec.Vec.from l h) =
      (Slice.from l h, fun s => alloc.vec.Vec.from s.val s.property) := by
  apply Prod.ext
  · simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.from]
  · funext s; apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.deref_mut]; rfl

theorem k_vec_clone {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (hcl : ∀ x, inst.clone x = ok x) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => hcl x))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [copied, bind_ok]

theorem k_slice_val_from {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l := by simp

theorem k_slice_idx {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Usize)
    (n : Nat) (hn : i.val = n) (hi : n < l.length) :
    Slice.index_usize (Slice.from l h) i = ok (l[n]'hi) := by
  simp [Slice.index_usize, hn, List.getElem?_eq_getElem hi]

theorem k_slice_idx0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: l) h) 0#usize = ok a :=
  k_slice_idx (a :: l) h 0#usize 0 rfl (by simp)

theorem k_slice_idx1 {α : Type} (a b : α) (l : List α) (h : (a :: b :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: b :: l) h) 1#usize = ok b :=
  k_slice_idx (a :: b :: l) h 1#usize 1 rfl (by simp)

theorem k_slice_idx2 {α : Type} (a b c : α) (l : List α)
    (h : (a :: b :: c :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: b :: c :: l) h) 2#usize = ok c :=
  k_slice_idx (a :: b :: c :: l) h 2#usize 2 rfl (by simp)

theorem k_slice_idx3 {α : Type} (a b c d : α) (l : List α)
    (h : (a :: b :: c :: d :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a :: b :: c :: d :: l) h) 3#usize = ok d :=
  k_slice_idx (a :: b :: c :: d :: l) h 3#usize 3 rfl (by simp)

theorem k_vec_deref_idx0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) :
    Slice.index_usize (alloc.vec.Vec.deref (alloc.vec.Vec.from (a :: l) h)) 0#usize = ok a := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val]

theorem k_vec_deref_idx1 {α : Type} (a b : α) (l : List α)
    (h : (a :: b :: l).length ≤ Usize.max) :
    Slice.index_usize (alloc.vec.Vec.deref (alloc.vec.Vec.from (a :: b :: l) h)) 1#usize = ok b := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val]

theorem k_slice_update {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Usize)
    (n : Nat) (hn : i.val = n) (x : α) (hi : n < l.length) :
    Slice.update (Slice.from l h) i x = ok (Slice.from (l.set n x) (by simpa using h)) := by
  simp [Slice.update, hn, List.getElem?_eq_getElem hi]

theorem k_slice_update0 {α : Type} (a : α) (l : List α) (h : (a :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a :: l) h) 0#usize x =
      ok (Slice.from (x :: l) (by simpa using h)) :=
  k_slice_update (a :: l) h 0#usize 0 rfl x (by simp)

theorem k_slice_update1 {α : Type} (a b : α) (l : List α)
    (h : (a :: b :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a :: b :: l) h) 1#usize x =
      ok (Slice.from (a :: x :: l) (by simpa using h)) :=
  k_slice_update (a :: b :: l) h 1#usize 1 rfl x (by simp)

theorem k_slice_update2 {α : Type} (a b c : α) (l : List α)
    (h : (a :: b :: c :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a :: b :: c :: l) h) 2#usize x =
      ok (Slice.from (a :: b :: x :: l) (by simpa using h)) :=
  k_slice_update (a :: b :: c :: l) h 2#usize 2 rfl x (by simp)

theorem k_slice_update3 {α : Type} (a b c d : α) (l : List α)
    (h : (a :: b :: c :: d :: l).length ≤ Usize.max) (x : α) :
    Slice.update (Slice.from (a :: b :: c :: d :: l) h) 3#usize x =
      ok (Slice.from (a :: b :: c :: x :: l) (by simpa using h)) :=
  k_slice_update (a :: b :: c :: d :: l) h 3#usize 3 rfl x (by simp)

theorem k_slice_len0 {α : Type} (h : ([] : List α).length ≤ Usize.max) :
    Slice.len (Slice.from ([] : List α) h) = 0#usize := by
  apply UScalar.eq_of_val_eq; simp

theorem k_slice_len1 {α : Type} (a : α) (h : [a].length ≤ Usize.max) :
    Slice.len (Slice.from [a] h) = 1#usize := by
  apply UScalar.eq_of_val_eq; simp

theorem k_slice_len2 {α : Type} (a b : α) (h : [a, b].length ≤ Usize.max) :
    Slice.len (Slice.from [a, b] h) = 2#usize := by
  apply UScalar.eq_of_val_eq; simp

theorem k_slice_len4 {α : Type} (a b c d : α) (h : [a, b, c, d].length ≤ Usize.max) :
    Slice.len (Slice.from [a, b, c, d] h) = 4#usize := by
  apply UScalar.eq_of_val_eq; simp

theorem k_vec_deref_len1 {α : Type} (a : α) (h : [a].length ≤ Usize.max) :
    Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.from [a] h)) = 1#usize := by
  apply UScalar.eq_of_val_eq; simp [BeamcProofs.Ssa.deref_val]

theorem k_vec_deref_len2 {α : Type} (a b : α) (h : [a, b].length ≤ Usize.max) :
    Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.from [a, b] h)) = 2#usize := by
  apply UScalar.eq_of_val_eq; simp [BeamcProofs.Ssa.deref_val]

theorem k_add_usize (a b c : Usize) (h : a.val + b.val = c.val) : a + b = ok c := by
  have hlt : a.val + b.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.add_spec (x := a) (y := b) hlt)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem k_sub_usize (a b c : Usize) (h : b.val ≤ a.val) (heq : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.sub_spec (x := a) (y := b) h)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem k_div_usize (a b c : Usize) (hb : b.val ≠ 0) (heq : a.val / b.val = c.val) :
    a / b = ok c := by
  obtain ⟨out, hout, hval⟩ := UScalar.div_spec (x := a) (y := b) hb
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem k_add_u32 (a b c : U32) (h : a.val + b.val = c.val) : a + b = ok c := by
  have hlt : a.val + b.val ≤ UScalar.max UScalarTy.U32 := by scalar_tac
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.add_spec (x := a) (y := b) hlt)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem k_sub_u32 (a b c : U32) (h : b.val ≤ a.val) (heq : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.sub_spec (x := a) (y := b) h)
  rw [hout]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem k_usize_add (a b c : Usize) (h : a.val + b.val = c.val) : a + b = ok c :=
  k_add_usize a b c h

theorem k_usize_sub (a b c : Usize) (h : a.val = b.val + c.val) : a - b = ok c :=
  k_sub_usize a b c (by omega) (by omega)

theorem k_u32_add (a b c : U32) (h : a.val + b.val = c.val) : a + b = ok c :=
  k_add_u32 a b c h

theorem k_u32_sub (a b c : U32) (h : a.val = b.val + c.val) : a - b = ok c :=
  k_sub_u32 a b c (by omega) (by omega)

theorem k_clone_u32 (x : U32) : core.clone.CloneU32.clone x = ok x := rfl

theorem k_cast_u32_usize (a : U32) (b : Usize) (h : a.val = b.val) :
    UScalar.cast .Usize a = b := by
  apply UScalar.eq_of_val_eq; simpa [BeamcProofs.Ssa.cast_usize] using h

theorem k_cast_usize_u32 (a : Usize) (b : U32) (h : a.val = b.val) :
    UScalar.cast .U32 a = b := by
  apply UScalar.eq_of_val_eq; simp [h]

theorem k_cast_u16_usize (x : U16) (y : Usize) (h : x.val = y.val) :
    UScalar.cast .Usize x = y := by
  apply UScalar.eq_of_val_eq; simp [h]

theorem k_hcast_usize_i64_zero : UScalar.hcast .I64 0#usize = 0#i64 := by
  apply IScalar.eq_of_val_eq; simp

theorem k_vec_len8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6, a7].length ≤ Usize.max) :
    alloc.vec.Vec.len (alloc.vec.Vec.from [a0, a1, a2, a3, a4, a5, a6, a7] h) = 8#usize := by
  apply UScalar.eq_of_val_eq; rfl

theorem k_slice_len8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α)
    (h : [a0, a1, a2, a3, a4, a5, a6, a7].length ≤ Usize.max) :
    Slice.len (Slice.from [a0, a1, a2, a3, a4, a5, a6, a7] h) = 8#usize := by
  apply UScalar.eq_of_val_eq; rfl

theorem k_vec_idx4 {α : Type} (a0 a1 a2 a3 a4 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: l) h) 4#usize = ok a4 :=
  k_vec_idx _ h 4#usize 4 rfl (by simp)

theorem k_vec_idx5 {α : Type} (a0 a1 a2 a3 a4 a5 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h) 5#usize = ok a5 :=
  k_vec_idx _ h 5#usize 5 rfl (by simp)

theorem k_vec_idx6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h) 6#usize = ok a6 :=
  k_vec_idx _ h 6#usize 6 rfl (by simp)

theorem k_vec_idx7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h) 7#usize = ok a7 :=
  k_vec_idx _ h 7#usize 7 rfl (by simp)

theorem k_slice_idx4 {α : Type} (a0 a1 a2 a3 a4 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: l) h) 4#usize = ok a4 :=
  k_slice_idx _ h 4#usize 4 rfl (by simp)

theorem k_slice_idx5 {α : Type} (a0 a1 a2 a3 a4 a5 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: l) h) 5#usize = ok a5 :=
  k_slice_idx _ h 5#usize 5 rfl (by simp)

theorem k_slice_idx6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) h) 6#usize = ok a6 :=
  k_slice_idx _ h 6#usize 6 rfl (by simp)

theorem k_slice_idx7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (l : List α)
    (h : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l).length ≤ Usize.max) :
    Slice.index_usize (Slice.from (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l) h) 7#usize = ok a7 :=
  k_slice_idx _ h 7#usize 7 rfl (by simp)

end BeamcProofs.Opt.Extracted.KernelEval
