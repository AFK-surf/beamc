/-
**Primitive kinds of a certified object** (R-RT-Prim): when `encode::verify::prims_certified`
accepts a program, every primitive descriptor of every function is of a kind the machine model's
`beamrt_prim` row describes (`MachEv.PrimRow`: `Raise { class }`, `RawRaise`, `ReRaise`). The
certified validator (`verify_encoded_layout_certified`) runs it, so no certified object passes
another kind to `beamrt_prim`.
-/
import BeamcProofs.EncodeVerifyCertified
import BeamcProofs.Opt.Interf.Base

open Aeneas Aeneas.Std Result ControlFlow
set_option maxHeartbeats 1000000

namespace BeamcProofs.EncodeVerify.PrimKinds

open BeamcCore.Verify BeamcCore.Mach BeamcCore.Opt

private theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

private theorem add1_ok (k k1 : Std.Usize) (h : k + 1#usize = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  rw [h] at this; simp at this; simpa using this.2.1

/-- A primitive kind of `MachEv.PrimRow`. -/
def PrimKindOk : ssa.PrimOp → Prop
  | .Raise _ | .RawRaise | .ReRaise => True
  | _ => False

/-- `prim_kind_certified` answering `true`. -/
theorem prim_kind_certified_true {op : ssa.PrimOp}
    (h : encode.verify.prim_kind_certified op = ok true) : PrimKindOk op := by
  cases op <;> simp_all [encode.verify.prim_kind_certified, PrimKindOk]

private theorem index_val {α : Type} (v : alloc.vec.Vec α) (k : Std.Usize) (x : α)
    (hk : k.val < v.val.length)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v k = ok x) :
    x = v.val[k.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have e : v[k.val]? = v.val[k.val]? := rfl
  rw [e, List.getElem?_eq_getElem hk] at h
  exact (Result.ok_injective h).symm

/-- The inner loop over one function's descriptors. -/
theorem inner_true (prims : alloc.vec.Vec ssa.PrimOp) (ok0 : Bool) (r : Bool)
    (h : encode.verify.prims_certified_loop0_loop0 ok0 prims 0#usize = ok r) (hr : r = true) :
    ok0 = true ∧ ∀ op ∈ prims.val, PrimKindOk op := by
  unfold encode.verify.prims_certified_loop0_loop0 at h
  have hlen : (alloc.vec.Vec.len prims).val = prims.val.length := by simp [alloc.vec.Vec.len]
  refine BeamcCore.Opt.InterfProofs.loop_ind _ (fun (z : Bool × Std.Usize) => prims.val.length - z.2.val)
    (fun z => z.1 = true → ok0 = true ∧ ∀ j, j < z.2.val → ∀ hj : j < prims.val.length,
      PrimKindOk prims.val[j])
    (fun y => y = true → ok0 = true ∧ ∀ op ∈ prims.val, PrimKindOk op) ?_
    (ok0, 0#usize) r (fun h0 => ⟨h0, fun j hj => by simp at hj⟩) h hr
  rintro ⟨okk, k⟩ hinv
  dsimp only at hinv
  constructor
  · intro y hy hyt
    simp only [encode.verify.prims_certified_loop0_loop0.body] at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      obtain ⟨h0, hall⟩ := hinv hyt
      refine ⟨h0, fun op hop => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hop
      have hk : prims.val.length ≤ k.val := by
        rw [← hlen]; exact Nat.le_of_not_lt (by simpa using hge)
      exact hall j (by omega) hj
  · intro x' hx
    simp only [encode.verify.prims_certified_loop0_loop0.body] at hx
    split at hx
    · rename_i hlt
      have hkl : k.val < prims.val.length := by rw [← hlen]; exact hlt
      obtain ⟨po, hpo, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have hpo' := index_val prims k po hkl hpo
      refine ⟨fun hf => ?_, by simp only; omega⟩
      simp only [Bool.and_eq_true] at hf
      obtain ⟨h0, hall⟩ := hinv hf.1
      refine ⟨h0, fun j hj hjl => ?_⟩
      simp only at hj
      by_cases hjk : j < k.val
      · exact hall j hjk hjl
      · have : j = k.val := by omega
        subst this
        rw [← hpo']
        exact prim_kind_certified_true (hf.2 ▸ hb)
    · cases Result.ok_injective hx

/-- **`prims_certified` accepting**: every primitive descriptor of every function is of a
`MachEv.PrimRow` kind. -/
theorem prims_certified_true (prog : mach.PhysMachProgram)
    (h : encode.verify.prims_certified prog = ok true) :
    ∀ f ∈ prog.functions.val, ∀ op ∈ f.prims.val, PrimKindOk op := by
  unfold encode.verify.prims_certified encode.verify.prims_certified_loop0 at h
  have hlen : (alloc.vec.Vec.len prog.functions).val = prog.functions.val.length := by
    simp [alloc.vec.Vec.len]
  refine BeamcCore.Opt.InterfProofs.loop_ind _ (fun (z : Bool × Std.Usize) => prog.functions.val.length - z.2.val)
    (fun z => z.1 = true → ∀ i, i < z.2.val → ∀ hi : i < prog.functions.val.length,
      ∀ op ∈ (prog.functions.val[i]).prims.val, PrimKindOk op)
    (fun y => y = true → ∀ f ∈ prog.functions.val, ∀ op ∈ f.prims.val, PrimKindOk op) ?_
    (true, 0#usize) true (fun _ i hi => by simp at hi) h rfl
  rintro ⟨okk, fi⟩ hinv
  dsimp only at hinv
  constructor
  · intro y hy hyt
    simp only [encode.verify.prims_certified_loop0.body] at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro f hf
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have : prog.functions.val.length ≤ fi.val := by
        rw [← hlen]; exact Nat.le_of_not_lt (by simpa using hge)
      exact hinv hyt i (by omega) hi
  · intro x' hx
    simp only [encode.verify.prims_certified_loop0.body] at hx
    split at hx
    · rename_i hlt
      have hil : fi.val < prog.functions.val.length := by rw [← hlen]; exact hlt
      obtain ⟨pmf, hpmf, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hfi1v := add1_ok _ _ hfi1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have hpmf' := index_val prog.functions fi pmf hil hpmf
      refine ⟨fun hf => ?_, by simp only; omega⟩
      obtain ⟨h0, hin⟩ := inner_true pmf.prims okk ok2 hok2 hf
      intro i hi hil'
      simp only at hi
      by_cases hik : i < fi.val
      · exact hinv h0 i hik hil'
      · have : i = fi.val := by omega
        subst this
        rw [← hpmf']
        exact hin
    · cases Result.ok_injective hx

end BeamcProofs.EncodeVerify.PrimKinds
