import BeamcProofs.Top.SortU64
import BeamcProofs.Top.FunIndexOfImage
import BeamcProofs.ScalarEval

/-!
# CLOSURE-KEY-UNIQUE: the row the model takes is the row the runtime finds (`U-LOAD-CLOSURE-KEY`)

beamrt finds a closure's linked local fun row by `(x-entry, num_free)` (`program.rs` `local_fun`, a
binary search of rows sorted by that key). The model's signature table (`programFuns`) takes the first
row with the closure's identity `(mod_atom, new_index)`. `compile_program_with` refuses an image whose
rows repeat an identity (`closure_rows::check_linked_keys_unique`). From that check:

* `linked_keys_nodup`: the identities `(mod_atom, new_index)` of the image's linked rows are distinct.
* `linked_rows_sorted`: the rows strictly increase by x-entry, so they are sorted by the runtime's key
  `(x-entry, num_free)` with no repeated key: what `binary_search_by_key` needs to find a row exactly
  when one has the key.
* `runtimeRow_unique`: with distinct x-entries (`linked_rows_xentries_nodup`), the runtime's key finds
  at most one row, so the search order does not matter.
* `linked_rows_find`: every row's x-entry is a function's, and every Mach closure (`MachClosure`, the
  target of a `MakeFun` site) has the row the runtime's key finds, with its free count and module
  (`check_local_funs`). So beamrt's fallback for a closure without a row (`intern_fun_entry`'s `None`:
  index 0) is not reached by compiled code.
* `programFuns_runtimeRow`: at a row the runtime finds, `programFuns` at that row's identity reads that
  same row (`num_free` captures of the function at its x-entry); conversely, every closure `programFuns`
  names is a row the runtime finds by its own x-entry and `num_free`.

Every fact is of checks the compile run made (`finish_checked`, `LinkedRowsChecked`); what they say is
about the bytes the runtime reads.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.ClosureKeyUnique

open BeamcCore.Opt BeamcCore.Mach BeamcProofs.Top BeamcProofs.Spec FullMachine
open BeamcProofs.Top.Orch (bind_eq_ok add1_ok deref_val_orch)
open BeamcProofs.Top.Orch.LocalFuns
open BeamcProofs.Opt.Escape (loop_success)

private theorem add_val {a b c : Std.Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; omega

private theorem sub_val {a b c : Std.Usize} (h : a - b = ok c) : c.val + b.val = a.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this; simp at this; omega

private theorem mul_val {a b c : Std.Usize} (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  have h' : UScalar.mul a b = ok c := h
  rw [h'] at e; simp at e; exact e.2.1

/-! ## The keys -/

/-- The key `check_linked_keys_unique` gives row `r`: its module atom above its `new_index`. -/
def keyAt (t : List Std.U8) (first r : Nat) : Nat :=
  rdv t (first + 28 * r + 8) * 2 ^ 32 + rdv t (first + 28 * r + 20)

theorem key_val {a b : Std.U32} {k : Std.U64}
    (h : UScalar.cast .U64 a <<< 32#i32 = ok k) :
    (k ||| UScalar.cast .U64 b).val = a.val * 2 ^ 32 + b.val := by
  have hs := UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U64 a) 32#i32 (UScalar.size .U64)
    (by decide) (by decide) rfl
  rw [h] at hs
  have kv := ((WP.spec_ok k).mp hs).1
  have ha : a.val < 2 ^ 32 := a.bv.isLt
  have hb : b.val < 2 ^ 32 := b.bv.isLt
  have kv' : k.val = a.val <<< 32 := by
    rw [kv, U32.cast_U64_val_eq]
    have e : (32#i32 : Std.I32).toNat = 32 := rfl
    rw [e]
    apply Nat.mod_eq_of_lt
    have sz : UScalar.size .U64 = 2 ^ 64 := by
      simp [U64.size, U64.numBits]
    rw [sz, Nat.shiftLeft_eq]
    omega
  rw [UScalar.val_or, U32.cast_U64_val_eq, kv', ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

theorem loop0_keys {tail : Slice Std.U8} {first rows : Std.Usize} {keys out : alloc.vec.Vec Std.U64}
    (he : keys.val = [])
    (h : BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop0 tail first rows keys 0#usize = ok out) :
    out.val.map (·.val) = (List.range rows.val).map (keyAt tail.val first.val) := by
  unfold BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop0 at h
  refine loop_success
    (fun (x : alloc.vec.Vec Std.U64 × Std.Usize) =>
      BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop0.body tail first rows x.1 x.2)
    (fun x => x.2.val ≤ rows.val ∧
      x.1.val.map (·.val) = (List.range x.2.val).map (keyAt tail.val first.val))
    (fun y => y.val.map (·.val) = (List.range rows.val).map (keyAt tail.val first.val)) ?_ ?_
    (keys, 0#usize) out ⟨by simp, by simp [he]⟩ h
  · rintro ⟨ks, r⟩ ⟨ks', r'⟩ ⟨le, I⟩ step
    dsimp only at le I step ⊢
    unfold BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop0.body at step
    split at step
    · rename_i hlt
      have hlt' : r.val < rows.val := hlt
      obtain ⟨i, hi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨at_, hat, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i4, hi4, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i5, hi5, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i6, hi6, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i7, hi7, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r1, hr1, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      rw [← e.1, ← e.2]
      have e3 : UScalar.cast .U64 i2 = i3 := Result.ok_injective hi3
      have e7 : UScalar.cast .U64 i6 = i7 := Result.ok_injective hi7
      have e8 : (i4 ||| i7) = i8 := Result.ok_injective hi8
      have row : (BeamcCore.Orch.closure_rows.ROW).val = 28 := by
        unfold BeamcCore.Orch.closure_rows.ROW; rfl
      have iv := mul_val hi
      have atv := add_val hat
      have i1v := add_val hi1
      have i5v := add_val hi5
      have r1v := add1_ok _ _ hr1
      have c8 : (8#usize : Std.Usize).val = 8 := rfl
      have c20 : (20#usize : Std.Usize).val = 20 := rfl
      rw [row] at iv
      have kv : i8.val = keyAt tail.val first.val r.val := by
        rw [← e8, ← e7]
        rw [← e3] at hi4
        rw [key_val hi4, rd32_val hi2, rd32_val hi6, i1v, i5v, atv, iv, c8, c20]
        rfl
      refine ⟨by omega, ?_⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ hk1, r1v, List.range_succ, List.map_append, List.map_append, I]
      simp [kv]
    · have e := Result.ok_injective step; simp at e
  · rintro ⟨ks, r⟩ y ⟨le, I⟩ step
    dsimp only at le I step ⊢
    unfold BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop0.body at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; simp at e
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      have hge' : ¬ r.val < rows.val := hge
      rw [← e, I, show r.val = rows.val by omega]

/-- Neighbours strictly increasing: the list has no repetition. -/
theorem nodup_of_neighbours {l : List Nat} (h : ∀ a, (hb : a + 1 < l.length) → l[a] < l[a + 1]) :
    l.Nodup := by
  have lt : ∀ d a, (hb : a + (d + 1) < l.length) → l[a] < l[a + (d + 1)] := by
    intro d
    induction d with
    | zero => intro a hb; exact h a hb
    | succ d ih =>
      intro a hb
      have h1 := ih a (by omega)
      have h2 := h (a + (d + 1)) (by omega)
      exact lt_trans h1 h2
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have := lt d i (by omega)
  simp only [Nat.add_assoc] at e this
  omega

theorem loop1_nodup {keys : alloc.vec.Vec Std.U64}
    (h : BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop1 keys true 1#usize = ok true) :
    (keys.val.map (·.val)).Nodup := by
  unfold BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop1 at h
  refine loop_success
    (fun (x : Bool × Std.Usize) =>
      BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop1.body keys x.1 x.2)
    (fun x => 1 ≤ x.2.val ∧ (x.1 = true → ∀ a, a + 1 < x.2.val → ∀ x y : Std.U64,
      keys.val[a]? = some x → keys.val[a + 1]? = some y → x.val < y.val))
    (fun y => y = true → (keys.val.map (·.val)).Nodup) ?_ ?_ (true, 1#usize) true
    ⟨by simp, fun _ a ha => by simp at ha⟩ h rfl
  · rintro ⟨o, k⟩ ⟨o', k'⟩ ⟨k1le, I⟩ step
    dsimp only at k1le I step ⊢
    unfold BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop1.body at step
    dsimp only at step
    split at step
    · obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, hk2, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      have i1v := sub_val hi1
      have one : (1#usize : Std.Usize).val = 1 := rfl
      have k2v := add1_ok _ _ hk2
      obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi2
      obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
      rw [← e.1, ← e.2]
      refine ⟨by omega, fun ho a ha x y hx hy => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
      by_cases hak : a + 1 < k.val
      · exact I ho.1 a hak x y hx hy
      · have ea : a = i1.val := by omega
        have ea' : a + 1 = k.val := by omega
        have hx' : x = i2 := by
          rw [ea, List.getElem?_eq_getElem l1] at hx
          rw [e1]; exact (Option.some.inj hx).symm
        have hy' : y = i3 := by
          rw [ea', List.getElem?_eq_getElem l2] at hy
          rw [e2]; exact (Option.some.inj hy).symm
        rw [hx', hy']
        exact ho.2
    · have e := Result.ok_injective step; simp at e
  · rintro ⟨o, k⟩ y ⟨-, I⟩ step
    dsimp only at I step ⊢
    unfold BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop1.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; simp at e
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      intro hy
      have lenv : (alloc.vec.Vec.len keys).val = keys.val.length := by simp [alloc.vec.Vec.len]
      have hge' : ¬ k.val < (alloc.vec.Vec.len keys).val := hge
      refine nodup_of_neighbours fun a hb => ?_
      simp only [List.length_map] at hb
      simp only [List.getElem_map]
      exact I (e.trans hy) a (by omega) _ _ (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem hb)

/-! ## The identities of the image's rows -/

/-- What `check_linked_keys_unique` tests on the tail and rows it read. -/
theorem keys_nodup_of_check {tail : Slice Std.U8} {first rows : Std.Usize}
    (h : (do
      let keys := alloc.vec.Vec.with_capacity Std.U64 rows
      let keys1 ← BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop0 tail first rows keys 0#usize
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys1)
      let s2 ← BeamcCore.Orch.opt.util.sort_u64 s1
      let keys2 := deref_mut_back s2
      BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop1 keys2 true 1#usize) = ok true) :
    ((List.range rows.val).map (keyAt tail.val first.val)).Nodup := by
  dsimp only at h
  obtain ⟨keys1, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨s1, back⟩, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hp : (s1, back) = alloc.vec.Vec.deref_mut keys1 := (Result.ok_injective hs1).symm
  have es : s1 = (alloc.vec.Vec.deref_mut keys1).1 := by rw [← hp]
  have eb : back = (alloc.vec.Vec.deref_mut keys1).2 := by rw [← hp]
  obtain ⟨s2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
  have nd := loop1_nodup h
  have perm := BeamcProofs.Top.SortU64.sort_u64_perm hs2
  have back2 : (back s2).val = s2.val := by
    rw [eb]; simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, Slice.val]
  have s1v : s1.val = keys1.val := by
    rw [es]; simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, Slice.val]
  rw [← loop0_keys (by simp [alloc.vec.Vec.with_capacity]) hk]
  rw [back2] at nd
  rw [s1v] at perm
  exact (perm.map _).nodup_iff.mp nd

/-- **CLOSURE-KEY-UNIQUE**: on an image `finish_checked` returned that `check_linked_keys_unique`
accepted, the linked local fun rows' closure identities `(mod_atom, new_index)` are distinct. -/
theorem linked_keys_nodup {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    (unique : BeamcCore.Orch.closure_rows.check_linked_keys_unique img = ok true) :
    ∃ rows : List ((Nat × Nat × Nat) × Nat), localFunIndexedRows img = some rows ∧
      (rows.map fun r => (r.1.2.2, r.2)).Nodup := by
  obtain ⟨tail, first, rows, hL, -, -, -, read⟩ := finish_checked_read_tail ends e0 e1 m target c img h
  refine ⟨_, hL, ?_⟩
  have hk := keys_nodup_of_check (tail := alloc.vec.Vec.deref tail) (first := first) (rows := rows)
    (read (fun tail first rows => do
        let keys := alloc.vec.Vec.with_capacity Std.U64 rows
        let keys1 ← BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop0 tail first rows keys 0#usize
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys1)
        let s2 ← BeamcCore.Orch.opt.util.sort_u64 s1
        let keys2 := deref_mut_back s2
        BeamcCore.Orch.closure_rows.check_linked_keys_unique_loop1 keys2 true 1#usize)
      (by unfold BeamcCore.Orch.closure_rows.check_linked_keys_unique at unique; exact unique))
  rw [deref_val_orch] at hk
  have e : ((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val)).map
      (fun r => (r.1.2.2, r.2)) = (List.range rows.val).map
        fun r => (rdv tail.val (first.val + 28 * r + 8), rdv tail.val (first.val + 28 * r + 20)) := by
    unfold rowsOf rowIndicesOf
    rw [List.zip_map', List.map_map]
    rfl
  rw [e]
  refine List.Nodup.of_map (fun p : Nat × Nat => p.1 * 2 ^ 32 + p.2) ?_
  rw [List.map_map]
  exact hk

/-! ## The two lookups -/

/-- **The linked rows are sorted by the runtime's key**: their x-entries strictly increase
(`check_linked_indices`, `RowLinked`), so no two rows share a key `(x-entry, num_free)` and the rows are
in its order: the precondition of beamrt's `binary_search_by_key` (`program::local_fun`). -/
theorem linked_rows_sorted {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    {fi ff : Slice Std.U32}
    (linked : BeamcCore.Orch.closure_rows.check_linked_indices img fi ff = ok true) :
    ∃ rows : List ((Nat × Nat × Nat) × Nat), localFunIndexedRows img = some rows ∧
      rows.Pairwise fun a b => a.1.1 < b.1.1 := by
  obtain ⟨tail, first, rows, hL, -, -, hlink⟩ := finish_checked_linked_rows ends e0 e1 m target c img h
  refine ⟨_, hL, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hj' : j < rows.val := by
    have := hj; simp [rowsOf, rowIndicesOf] at this; omega
  have := (hlink fi ff linked j hj').1 i hij
  simpa [rowsOf, rowIndicesOf, List.getElem_zip] using this

/-- beamrt's lookup (`program::local_fun`): the linked row whose key `(x-entry, num_free)` is the
closure's. The runtime searches rows sorted by that key; `runtimeRow_unique` is why the order of the
search does not matter. -/
def runtimeRow (rows : List ((Nat × Nat × Nat) × Nat)) (x n : Nat) : Option ((Nat × Nat × Nat) × Nat) :=
  rows.find? fun r => r.1.1 == x && r.1.2.1 == n

/-- In a list whose images by `f` are distinct, two members with the same image are the same. -/
theorem eq_of_map_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b := by
  intro l nd a b ha hb e
  exact List.inj_on_of_nodup_map nd ha hb e

/-- The runtime's key finds at most one row: any row with that key is the one found. -/
theorem runtimeRow_unique {rows : List ((Nat × Nat × Nat) × Nat)} (nd : (rows.map (·.1.1)).Nodup)
    {q : (Nat × Nat × Nat) × Nat} (hq : q ∈ rows) : runtimeRow rows q.1.1 q.1.2.1 = some q := by
  unfold runtimeRow
  cases hf : rows.find? (fun r => r.1.1 == q.1.1 && r.1.2.1 == q.1.2.1) with
  | none =>
    have := List.find?_eq_none.mp hf q hq
    simp at this
  | some r =>
    have hr := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    rw [eq_of_map_nodup (f := fun r : (Nat × Nat × Nat) × Nat => r.1.1) nd
      (List.mem_of_find?_eq_some hf) hq hr.1]

theorem runtimeRow_mem {rows : List ((Nat × Nat × Nat) × Nat)} {x n : Nat}
    {q : (Nat × Nat × Nat) × Nat} (h : runtimeRow rows x n = some q) :
    q ∈ rows ∧ q.1.1 = x ∧ q.1.2.1 = n := by
  have hr := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  exact ⟨List.mem_of_find?_eq_some h, hr.1, hr.2⟩

/-- The row the model takes for the identity of a row `q` is `q`. -/
theorem modelRow_unique {rows : List ((Nat × Nat × Nat) × Nat)}
    (nd : (rows.map fun r => (r.1.2.2, r.2)).Nodup) {q : (Nat × Nat × Nat) × Nat} (hq : q ∈ rows) :
    rows.find? (fun r => r.1.2.2 == q.1.2.2 && r.2 == q.2) = some q := by
  cases hf : rows.find? (fun r => r.1.2.2 == q.1.2.2 && r.2 == q.2) with
  | none =>
    have := List.find?_eq_none.mp hf q hq
    simp at this
  | some r =>
    have hr := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    rw [eq_of_map_nodup (f := fun r : (Nat × Nat × Nat) × Nat => (r.1.2.2, r.2)) nd
      (List.mem_of_find?_eq_some hf) hq (by simp [hr.1, hr.2])]

/-- **The runtime's lookup succeeds where compiled code makes a closure, on a function's row**
(`check_local_funs`): every linked row's x-entry is a function's, and for every Mach closure of
function `fid` of module `mod` with `n` captures, the runtime's key `(fid's x-entry, n)` finds a row,
of module `mod`. -/
theorem linked_rows_find {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ rows : List ((Nat × Nat × Nat) × Nat), localFunIndexedRows img = some rows ∧
      (∀ q ∈ rows, ∃ cf ∈ img.funcs.val, cf.xentry.val = q.1.1 ∧ cf.xentry.val ≠ 0) ∧
      ((rows.map (·.1.1)).Nodup → ∀ mod fid n, MachClosure m target mod fid n →
        ∃ q cf, img.funcs.val[fid]? = some cf ∧ runtimeRow rows cf.xentry.val n = some q ∧
          q.1.2.2 = mod) := by
  obtain ⟨tail, first, rows, hL, hto, -, hfun, -⟩ := finish_checked_read_tail ends e0 e1 m target c img h
  have hlen : (rowsOf tail.val first.val rows.val).length = rows.val := by simp [rowsOf]
  have hlen' : (rowIndicesOf tail.val first.val rows.val).length = rows.val := by simp [rowIndicesOf]
  refine ⟨_, hL, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hr, e⟩ := List.getElem_of_mem hq
    have hr' : r < rows.val := by
      rw [List.length_zip, hlen, hlen'] at hr; omega
    obtain ⟨g, cf, hcf, hx, hnz⟩ := hfun r hr'
    refine ⟨cf, List.mem_of_getElem? hcf, ?_, hnz⟩
    rw [hx, ← e]
    simp [rowsOf, List.getElem_zip]
  · intro nd mod fid n hmc
    have ht := hto mod fid n hmc
    unfold tailFuns at ht
    split at ht
    · cases ht
    rename_i cf hcf
    split at ht
    · cases ht
    split at ht
    · cases ht
    rename_i ρ hfind
    split at ht
    swap
    · cases ht
    rename_i hm
    have hn : ρ.2.1 = n := Option.some.inj ht
    have hx := List.find?_some hfind
    simp only [beq_iff_eq] at hx
    obtain ⟨r, hr, e⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfind)
    have hrz : r < ((rowsOf tail.val first.val rows.val).zip
        (rowIndicesOf tail.val first.val rows.val)).length := by
      rw [List.length_zip, hlen']; rw [hlen] at hr ⊢; omega
    refine ⟨((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val))[r],
      cf, hcf, ?_, ?_⟩
    · have := runtimeRow_unique nd (List.getElem_mem hrz)
      rw [List.getElem_zip] at this ⊢
      simp only [e, hx, hn] at this ⊢
      exact this
    · rw [List.getElem_zip]
      simp only [e]
      exact hm

/-- **`U-LOAD-CLOSURE-KEY`: `programFuns`' row is the runtime's row.** On an image the run returned
(`finish_checked`, `LinkedRowsChecked`), with `rows` its linked local fun rows:

* the rows are sorted by the runtime's key, with no repeated key;
* the row `q` the runtime finds for a closure's `(x-entry, num_free)` is the row `programFuns` reads at
  `q`'s identity `(mod_atom, new_index)`: its signature is that of the function at the x-entry, with
  the closure's `num_free` captures;
* every closure `programFuns` names is such a row, found by its own x-entry and `num_free`;
* for every Mach closure the runtime's key finds a row, of its module. -/
theorem programFuns_runtimeRow {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    {beam : BeamcCore.Lift.beam.BeamProgram} (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    (linked : LinkedRowsChecked beam m img) :
    ∃ rows : List ((Nat × Nat × Nat) × Nat), localFunIndexedRows img = some rows ∧
      (rows.Pairwise fun a b => a.1.1 < b.1.1) ∧
      (∀ x n q, runtimeRow rows x n = some q → ∃ cf ∈ img.funcs.val, cf.xentry.val ≠ 0 ∧
        cf.xentry.val = x ∧ programFuns img q.1.2.2 q.2 = some ⟨cf.arity.val - n, n⟩) ∧
      (∀ mod index sig, programFuns img mod index = some sig →
        ∃ q, runtimeRow rows q.1.1 q.1.2.1 = some q ∧ q.1.2.2 = mod ∧ q.2 = index ∧
          sig.captures = q.1.2.1 ∧ ∃ cf ∈ img.funcs.val, cf.xentry.val ≠ 0 ∧ cf.xentry.val = q.1.1 ∧
            sig.arity = cf.arity.val - q.1.2.1) ∧
      (∀ mod fid n, MachClosure m target mod fid n →
        ∃ q cf, img.funcs.val[fid]? = some cf ∧ runtimeRow rows cf.xentry.val n = some q ∧
          q.1.2.2 = mod) := by
  obtain ⟨keys, fi, ff, -, -, hidx, huniq⟩ := linked
  obtain ⟨rows, hL, ndx⟩ := linked_rows_xentries_nodup ends e0 e1 m target c img h hidx
  obtain ⟨rows', hL', ndk⟩ := linked_keys_nodup ends e0 e1 m target c img h huniq
  obtain rfl : rows = rows' := Option.some.inj (hL.symm.trans hL')
  obtain ⟨rows'', hL'', sorted⟩ := linked_rows_sorted ends e0 e1 m target c img h hidx
  obtain rfl : rows = rows'' := Option.some.inj (hL.symm.trans hL'')
  obtain ⟨rows3, hL3, hfun, hfind⟩ := linked_rows_find ends e0 e1 m target c img h
  obtain rfl : rows = rows3 := Option.some.inj (hL.symm.trans hL3)
  refine ⟨rows, hL, sorted, ?_, ?_, hfind ndx⟩
  · intro x n q hq
    obtain ⟨mem, hx, hn⟩ := runtimeRow_mem hq
    obtain ⟨cf0, mem0, hx0, hnz0⟩ := hfun q mem
    cases hcf : img.funcs.val.find? (fun cf => cf.xentry.val != 0 && cf.xentry.val == x) with
    | none =>
      have := List.find?_eq_none.mp hcf cf0 mem0
      simp [hnz0, hx0, hx] at this
      exact absurd ((hx0.trans hx).trans this) hnz0
    | some cf =>
      have ck := List.find?_some hcf
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ck
      refine ⟨cf, List.mem_of_find?_eq_some hcf, ck.1, ck.2, ?_⟩
      unfold programFuns
      rw [hL]
      simp only [Option.bind_eq_bind, Option.bind_some, modelRow_unique ndk mem, hx, hcf, hn,
        Option.pure_def]
  · intro mod index sig hs
    unfold programFuns at hs
    rw [hL] at hs
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hs
    obtain ⟨q, hq, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨cf, hcf, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hsig := (Option.some.inj hs).symm
    have qk := List.find?_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at qk
    have ck := List.find?_some hcf
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ck
    exact ⟨q, runtimeRow_unique ndx (List.mem_of_find?_eq_some hq), qk.1, qk.2, by rw [hsig],
      cf, List.mem_of_find?_eq_some hcf, ck.1, ck.2, by rw [hsig]⟩

end BeamcProofs.Top.ClosureKeyUnique
