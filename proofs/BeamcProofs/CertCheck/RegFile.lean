import BeamcProofs.CertCheck.SubstMemo
import BeamcProofs.CertCheck.ArenaFacts
import BeamcProofs.RouteB.Checker.MachInv

/-!
# The checker's register file (`MState.regs`) and fresh nodes (rule 5)

`reg_get` / `reg_set` keep `st.regs` as a table sorted by register (binary search `find_reg`,
insertion `insert_pair`). What soundness needs:
* `insert_pair_eq`: `insert_pair v i x` is the list insertion at `i` (from `= ok`);
* `find_reg_spec`: on a sorted table, `find_reg` is the lower bound of `r`;
* `reg_get_spec`: `reg_get` returns the stored node of `r`, or a new fresh node it records (the
  table stays sorted; the arena grows only by that fresh node);
* `reg_set_spec`: after `reg_set r x`, register `r` holds only `x` and every other register what
  it held (`RegHolds`, `RouteB/Checker/MachInv.lean`); this is where sortedness is needed (a
  second entry for `r` would keep a stale node);
* `fresh_new` (P1 / V5): `fresh`'s node is pushed at index `len` and its `Fresh k` is new
  (`k` above every `Fresh` already in the arena, `FreshBound`).
-/

namespace BeamcProofs.CertCheck.RegFile

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok push_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok vec_index_mut_ok)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState

/-! ## `insert_pair` is the list insertion -/

/-- One shift step of `insert_pair`'s loop: copying `u[k-1]` into slot `k` moves the hole down. -/
theorem shift_step {α} (L : List α) (k : Nat) (hk : 0 < k) (hkL : k ≤ L.length) (y : α) :
    (L.take k ++ y :: L.drop k).set k L[k - 1] =
      L.take (k - 1) ++ L[k - 1] :: L.drop (k - 1) := by
  have hk1 : k - 1 < L.length := by omega
  have hlen : (L.take k).length = k := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlen]
  simp only [Nat.sub_self, List.set_cons_zero]
  have e1 : L.take k = L.take (k - 1) ++ [L[k - 1]] := by
    have := List.take_succ_eq_append_getElem hk1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  have e2 : L.drop (k - 1) = L[k - 1] :: L.drop k := by
    rw [List.drop_eq_getElem_cons hk1]
    congr 2; omega
  rw [e1, e2]
  simp only [List.append_assoc, List.singleton_append]

/-- **`insert_pair v i x` inserts `x` at `i`** (from `= ok`, so `i ≤ len`). -/
theorem insert_pair_eq {v w : alloc.vec.Vec (U32 × U32)} {i : Usize} {x : U32 × U32}
    (h : certcheck_word.insert_pair v i x = ok w) :
    i.val ≤ v.val.length ∧ w.val = v.val.take i.val ++ x :: v.val.drop i.val := by
  unfold certcheck_word.insert_pair at h
  obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv1' := vec_push_ok hv1
  obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, hv2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back⟩, hback, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  okc h
  obtain ⟨hilt, hset⟩ := vec_index_mut_ok hback
  have hkv : k.val = v.val.length := by
    have := UScalar.sub_equiv (alloc.vec.Vec.len v1) 1#usize
    rw [hk] at this
    simp [alloc.vec.Vec.len, hv1'] at this
    omega
  let L := v.val
  -- the shift loop: `u = L.take k ++ y :: L.drop k`, `k ≤ len`, and `k ≥ i` when `i ≤ len`
  have shift := BeamcProofs.Opt.Escape.loop_success
    (fun (s : alloc.vec.Vec (U32 × U32) × Usize) => certcheck_word.insert_pair_loop.body i s.1 s.2)
    (fun s => s.2.val ≤ L.length ∧ (i.val ≤ L.length → i.val ≤ s.2.val) ∧
      ∃ y, s.1.val = L.take s.2.val ++ y :: L.drop s.2.val)
    (fun (r : alloc.vec.Vec (U32 × U32)) => ∃ kk : Nat, kk ≤ L.length ∧ kk ≤ i.val ∧
      (i.val ≤ L.length → i.val ≤ kk) ∧ ∃ y, r.val = L.take kk ++ y :: L.drop kk)
    (by
      rintro ⟨u, kk⟩ ⟨u', kk'⟩ ⟨hle, hge, y, hu⟩ step
      simp only at hle hge hu
      unfold certcheck_word.insert_pair_loop.body at step
      try dsimp only at step
      split at step
      · rename_i hgt
        obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨prev, hprev, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, bk⟩, hbk, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        try simp only
        have hi1v : i1.val = kk.val - 1 := by
          have := UScalar.sub_equiv kk 1#usize
          rw [hi1] at this; simp at this; omega
        have hgt' : i.val < kk.val := by scalar_tac
        obtain ⟨hlt, hpv⟩ := vidx_ok _ _ _ hprev
        obtain ⟨-, hs⟩ := vec_index_mut_ok hbk
        refine ⟨by omega, fun _ => by omega, L[kk.val - 1]'(by omega), ?_⟩
        show (bk prev).val = _
        have hk1 : kk.val - 1 < L.length := by omega
        have hpL : prev = L[kk.val - 1] := by
          have e1 := List.getElem?_eq_getElem hlt
          rw [← hpv, hi1v, hu, List.getElem?_append_left (by simp; omega),
            List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hk1] at e1
          exact (Option.some.inj e1).symm
        rw [hs, hu, hpL, show i1.val = kk.val - 1 from hi1v]
        exact shift_step L kk.val (by omega) (by omega) y
      · okc step)
    (by
      rintro ⟨u, kk⟩ r ⟨hle, hge, y, hu⟩ step
      simp only at hle hge hu
      unfold certcheck_word.insert_pair_loop.body at step
      try dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        okc step
      · rename_i hng
        simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
        subst step
        exact ⟨kk.val, hle, by scalar_tac, hge, y, hu⟩)
  unfold certcheck_word.insert_pair_loop at hv2
  obtain ⟨kk, hle, hki, hge, y, hu⟩ := shift _ _
    ⟨by simp [hkv, L], fun h => by simp [hkv, L]; omega,
      x, by simp [hv1', hkv, L]⟩ hv2
  have hv2len : v2.val.length = L.length + 1 := by rw [hu]; simp; omega
  have hiL : i.val ≤ L.length := by omega
  have hkk : kk = i.val := by have := hge hiL; omega
  subst hkk
  refine ⟨hiL, ?_⟩
  show (back x).val = _
  rw [hset, hu]
  have hlen : (L.take i.val).length = i.val := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlen]
  simp only [Nat.sub_self, List.set_cons_zero]
  rfl

/-! ## The sorted table and `find_reg` -/

/-- The register table is sorted by register, strictly (no two entries for one register). -/
def Sorted (l : List (U32 × U32)) : Prop := l.Pairwise (fun a b => a.1.val < b.1.val)

theorem sorted_lt {l : List (U32 × U32)} (hs : Sorted l) {a b : Nat} (ha : a < l.length)
    (hb : b < l.length) (hab : a < b) : l[a].1.val < l[b].1.val :=
  List.pairwise_iff_getElem.mp hs a b ha hb hab

theorem sorted_le {l : List (U32 × U32)} (hs : Sorted l) {a b : Nat} (ha : a < l.length)
    (hb : b < l.length) (hab : a ≤ b) : l[a].1.val ≤ l[b].1.val := by
  rcases Nat.lt_or_eq_of_le hab with h | h
  · exact Nat.le_of_lt (sorted_lt hs ha hb h)
  · subst h; exact Nat.le_refl _

/-- `i` is the lower bound of `r` in `l`. -/
def LowerBound (l : List (U32 × U32)) (r : Nat) (i : Nat) : Prop :=
  i ≤ l.length ∧ (∀ j (hj : j < l.length), j < i → l[j].1.val < r) ∧
    (∀ j (hj : j < l.length), i ≤ j → r ≤ l[j].1.val)

/-- **`find_reg` is the lower bound** on a sorted table. -/
theorem find_reg_spec {s : Slice (U32 × U32)} {r : U32} {i : Usize} (hs : Sorted s.val)
    (h : certcheck_mach.find_reg s r = ok i) : LowerBound s.val r.val i.val := by
  unfold certcheck_mach.find_reg at h
  have run := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Usize × Usize) => certcheck_mach.find_reg_loop.body s r x.1 x.2)
    (fun x => x.1.val ≤ x.2.val ∧ x.2.val ≤ s.val.length ∧
      (∀ j (hj : j < s.val.length), j < x.1.val → s.val[j].1.val < r.val) ∧
      (∀ j (hj : j < s.val.length), x.2.val ≤ j → r.val ≤ s.val[j].1.val))
    (fun (y : Usize) => LowerBound s.val r.val y.val)
    (by
      rintro ⟨lo, hi⟩ ⟨lo', hi'⟩ ⟨h1, h2, h3, h4⟩ step
      simp only at h1 h2 h3 h4
      unfold certcheck_mach.find_reg_loop.body at step
      try dsimp only at step
      split at step
      · rename_i hlt
        obtain ⟨t, ht, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨mid, hmid, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨km, vm⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        have htv : t.val = lo.val + hi.val := by
          have := UScalar.add_equiv lo hi
          rw [ht] at this; simp at this; omega
        have hmv : mid.val = t.val / 2 := by
          obtain ⟨z, hz, hzv, -⟩ := UScalar.div_bv_spec t (y := 2#usize) (by simp)
          rw [hmid] at hz
          cases Result.ok_injective hz
          simpa using hzv
        have hlt' : lo.val < hi.val := by scalar_tac
        obtain ⟨hml, hkm⟩ := sidx_ok _ _ _ hidx
        have hkm1 : km = s.val[mid.val].1 := by rw [← hkm]
        change (if km < r then _ else _) = _ at step
        split at step
        · rename_i hless
          obtain ⟨lo1, hlo1, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hlo1v : lo1.val = mid.val + 1 := by
            have := UScalar.add_equiv mid 1#usize
            rw [hlo1] at this; simp at this; omega
          have hkr : s.val[mid.val].1.val < r.val := by
            rw [← hkm1]; scalar_tac
          refine ⟨by simp only; omega, h2, fun j hj hji => ?_, h4⟩
          simp only at hji
          exact Nat.lt_of_le_of_lt (sorted_le hs hj hml (by omega)) hkr
        · rename_i hnless
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hkr : r.val ≤ s.val[mid.val].1.val := by
            rw [← hkm1]; scalar_tac
          refine ⟨by simp only; omega, by simp only; omega, h3, fun j hj hji => ?_⟩
          simp only at hji
          exact Nat.le_trans hkr (sorted_le hs hml hj hji)
      · okc step)
    (by
      rintro ⟨lo, hi⟩ y ⟨h1, h2, h3, h4⟩ step
      simp only at h1 h2 h3 h4
      unfold certcheck_mach.find_reg_loop.body at step
      try dsimp only at step
      split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨km, vm⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        change (if km < r then _ else _) = _ at step
        split at step
        · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          okc step
        · okc step
      · rename_i hge
        simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
        subst step
        have : hi.val ≤ lo.val := by scalar_tac
        exact ⟨by omega, h3, fun j hj hji => h4 j hj (by omega)⟩)
  unfold certcheck_mach.find_reg_loop at h
  exact run _ _ ⟨by simp, by simp [Slice.len], fun j _ hj => absurd hj (by simp),
    fun j hj hji => absurd hj (by simp [Slice.len] at hji; omega)⟩ h

/-- Inserting at the lower bound of a register not in the table keeps it sorted. -/
theorem sorted_insert {l : List (U32 × U32)} {r : U32} {x : U32} {i : Nat} (hs : Sorted l)
    (lb : LowerBound l r.val i) (hne : ∀ (hi : i < l.length), l[i].1 ≠ r) :
    Sorted (l.take i ++ (r, x) :: l.drop i) := by
  obtain ⟨hil, hbelow, habove⟩ := lb
  have hl : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have sT : Sorted (l.take i) := (List.Pairwise.sublist (List.take_sublist _ _) hs)
  have sD : Sorted (l.drop i) := (List.Pairwise.sublist (List.drop_sublist _ _) hs)
  unfold Sorted
  rw [List.pairwise_append]
  refine ⟨sT, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, sD⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rw [List.getElem_drop]
    have hij : i + j < l.length := by simp at hj; omega
    have hle := habove (i + j) hij (by omega)
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        exfalso
        apply hne (by omega)
        apply UScalar.eq_of_val_eq
        simp only [Nat.add_zero] at h
        exact h.symm
      · have h0 : r.val ≤ l[i].1.val := habove i (by omega) (Nat.le_refl _)
        have := sorted_lt hs (a := i) (b := i + j) (by omega) hij (by omega)
        rcases Nat.lt_or_eq_of_le h0 with h0 | h0
        · omega
        · exfalso
          apply hne (by omega)
          apply UScalar.eq_of_val_eq
          exact h0.symm
  · intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hj' : j < l.length := by simp at hj; omega
    have hji : j < i := by simp at hj; omega
    rw [List.getElem_take]
    rcases List.mem_cons.mp hb with e | hb
    · subst e; exact hbelow j hj' hji
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_drop]
      exact sorted_lt hs hj' (by simp at hk; omega) (by omega)

/-- Overwriting an entry's node keeps the table sorted. -/
theorem sorted_set {l : List (U32 × U32)} {i : Nat} {r x : U32} (hs : Sorted l)
    (hi : i < l.length) (hr : l[i].1 = r) : Sorted (l.set i (r, x)) := by
  unfold Sorted at *
  rw [List.pairwise_iff_getElem] at *
  intro a b ha hb hab
  simp only [List.length_set] at ha hb
  have key : ∀ c (hc : c < l.length), ((l.set i (r, x))[c]'(by simpa using hc)).1.val =
      l[c].1.val := by
    intro c hc
    rw [List.getElem_set]
    split
    · subst_vars; rfl
    · rfl
  rw [key a ha, key b hb]
  exact hs a b ha hb hab

/-! ## `reg_get` / `reg_set` -/

/-- **`reg_get` reads the table**: either `r`'s stored node (state and arena unchanged), or a new
fresh node recorded for `r` (the arena grows by that node only, see `fresh_spec`). The table stays
sorted. **NO-PIN-BIND**: for SP / `ctx` it answers `NONE` and changes nothing. -/
theorem reg_get_spec {ar ar' : Arena} {st st' : MState} {r x : U32}
    (hs : Sorted st.regs.val)
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) :
    Sorted st'.regs.val ∧
      ((ar' = ar ∧ st' = st ∧ (RegHolds st r.val x.val ∨ x = ssa_sym.sym.NONE)) ∨
       (ssa_sym.sym.Arena.impl.fresh ar = ok (x, ar') ∧
        (¬ ∃ y, RegHolds st r.val y) ∧ st' = { st with regs := st'.regs } ∧
        ∀ r' y, RegHolds st' r' y ↔ (r' = r.val ∧ y = x.val) ∨ RegHolds st r' y)) := by
  unfold certcheck_mach.reg_get at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hpin : b = true
  · subst hpin
    simp only [if_true] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨hs, Or.inl ⟨rfl, rfl, .inr rfl⟩⟩
  have hb' : b = false := by simpa using hpin
  subst hb'
  simp only [Bool.false_eq_true, if_false] at h
  have lb := find_reg_spec (s := alloc.vec.Vec.deref st.regs)
    (by simpa using hs) hi
  simp only [BeamcProofs.Ssa.deref_val] at lb
  -- the insertion branch, shared by both "not found" cases
  have ins : ∀ (hne : ∀ (hil : i.val < st.regs.val.length), st.regs.val[i.val].1 ≠ r),
      (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') →
      Sorted st'.regs.val ∧
      ((ar' = ar ∧ st' = st ∧ (RegHolds st r.val x.val ∨ x = ssa_sym.sym.NONE)) ∨
       (ssa_sym.sym.Arena.impl.fresh ar = ok (x, ar') ∧
        (¬ ∃ y, RegHolds st r.val y) ∧ st' = { st with regs := st'.regs } ∧
        ∀ r' y, RegHolds st' r' y ↔ (r' = r.val ∧ y = x.val) ∨ RegHolds st r' y)) := by
    intro hne h
    obtain ⟨⟨x1, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨-, hvv⟩ := insert_pair_eq hv
    -- no entry for `r`: below `i` keys are `< r`, from `i` they are `≥ r` and the one at `i` is not
    have none : ¬ ∃ y, RegHolds st r.val y := by
      rintro ⟨y, e, he, h1, -⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      rcases Nat.lt_or_ge j i.val with hji | hji
      · have := lb.2.1 j hj hji; omega
      · have h0 := lb.2.2 i.val (by omega) (Nat.le_refl _)
        have hle := sorted_le hs (a := i.val) (b := j) (by omega) hj hji
        have hne' := hne (by omega)
        have : st.regs.val[i.val].1.val ≠ r.val := fun e => hne' (UScalar.eq_of_val_eq e)
        omega
    refine ⟨?_, Or.inr ⟨hf, none, rfl, fun r' y => ?_⟩⟩
    · show Sorted v.val
      rw [hvv]; exact sorted_insert hs lb hne
    · unfold RegHolds
      show (∃ e ∈ v.val, _) ↔ _
      rw [hvv]
      constructor
      · rintro ⟨e, he, h1, h2⟩
        rcases List.mem_append.mp he with m | m
        · exact Or.inr ⟨e, List.mem_of_mem_take m, h1, h2⟩
        · rcases List.mem_cons.mp m with m | m
          · subst m; exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨e, List.mem_of_mem_drop m, h1, h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨e, he, h1, h2⟩)
        · exact ⟨(r, x1), by simp, rfl, rfl⟩
        · refine ⟨e, ?_, h1, h2⟩
          rw [← List.take_append_drop i.val st.regs.val] at he
          rcases List.mem_append.mp he with m | m
          · exact List.mem_append_left _ m
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
  try dsimp only at h
  split at h
  · rename_i hil
    obtain ⟨⟨k, v⟩, hidx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, hkv⟩ := vidx_ok _ _ _ hidx
    change (if k = r then ok (v, ar, st) else _) = _ at h
    split at h
    · rename_i hk
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨hs, Or.inl ⟨rfl, rfl, .inl ⟨(k, _), ?_, by rw [hk], rfl⟩⟩⟩
      rw [hkv]; exact List.getElem_mem hl
    · rename_i hk
      exact ins (fun _ e => hk (by rw [← e, ← hkv])) h
  · rename_i hil
    exact ins (fun hil' => absurd (by scalar_tac : i.val < st.regs.val.length) (by
      simp [alloc.vec.Vec.len] at hil; omega)) h

/-- **NO-PIN-BIND, `reg_get`**: a register `reg_get` binds is neither SP nor `ctx`, and the pinned
register numbers never change. -/
theorem reg_get_unpinned {ar ar' : Arena} {st st' : MState} {r x : U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) :
    st'.sp_reg = st.sp_reg ∧ st'.ctx_reg = st.ctx_reg ∧
      (st' = st ∨ (r ≠ st.sp_reg ∧ r ≠ st.ctx_reg ∧ st' = { st with regs := st'.regs } ∧
        ∀ e ∈ st'.regs.val, e.1 = r ∨ e ∈ st.regs.val)) := by
  unfold certcheck_mach.reg_get at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold certcheck_mach.pinned at hb
  have npin : b = false → r ≠ st.sp_reg ∧ r ≠ st.ctx_reg := by
    intro hf; subst hf
    split at hb
    · cases Result.ok_injective hb
    · rename_i hsp
      exact ⟨hsp, fun e => by have := Result.ok_injective hb; simp [e] at this⟩
  have ins : r ≠ st.sp_reg ∧ r ≠ st.ctx_reg →
      (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') →
      st'.sp_reg = st.sp_reg ∧ st'.ctx_reg = st.ctx_reg ∧
        (st' = st ∨ (r ≠ st.sp_reg ∧ r ≠ st.ctx_reg ∧ st' = { st with regs := st'.regs } ∧
          ∀ e ∈ st'.regs.val, e.1 = r ∨ e ∈ st.regs.val)) := by
    intro hp h
    obtain ⟨⟨x1, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨-, hvv⟩ := insert_pair_eq hv
    refine ⟨rfl, rfl, .inr ⟨hp.1, hp.2, rfl, fun e he => ?_⟩⟩
    change e ∈ v.val at he
    rw [hvv] at he
    rcases List.mem_append.mp he with m | m
    · exact .inr (List.mem_of_mem_take m)
    · rcases List.mem_cons.mp m with m | m
      · exact .inl (by rw [m])
      · exact .inr (List.mem_of_mem_drop m)
  cases b
  · simp only [Bool.false_eq_true, if_false] at h
    have hp := npin rfl
    split at h
    · obtain ⟨⟨k, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if k = r then ok (v, ar, st) else _) = _ at h
      split at h
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        exact ⟨rfl, rfl, .inl rfl⟩
      · exact ins hp h
    · exact ins hp h
  · simp only [if_true] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact ⟨rfl, rfl, .inl rfl⟩

/-- **`reg_set r x`**: afterwards `r` holds only `x`, every other register what it held; the table
stays sorted and nothing else in the state changes. -/
theorem reg_set_spec {st st' : MState} {r x : U32} (hs : Sorted st.regs.val)
    (h : certcheck_mach.reg_set st r x = ok st') :
    Sorted st'.regs.val ∧ st' = { st with regs := st'.regs } ∧
      ∀ r' y, RegHolds st' r' y ↔ (r' = r.val ∧ y = x.val) ∨ (r' ≠ r.val ∧ RegHolds st r' y) := by
  unfold certcheck_mach.reg_set at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have lb := find_reg_spec (s := alloc.vec.Vec.deref st.regs)
    (by simpa using hs) hi
  simp only [BeamcProofs.Ssa.deref_val] at lb
  -- every entry for `r` sits at `i`
  have only_i : ∀ j (hj : j < st.regs.val.length), st.regs.val[j].1.val = r.val → j = i.val := by
    intro j hj hjr
    rcases Nat.lt_or_ge j i.val with hji | hji
    · have := lb.2.1 j hj hji; omega
    · rcases Nat.lt_or_eq_of_le hji with hji | hji
      · have h0 := lb.2.2 i.val (by omega) (Nat.le_refl _)
        have := sorted_lt hs (a := i.val) (b := j) (by omega) hj hji
        omega
      · exact hji.symm
  have ins : ∀ (hne : ∀ (hil : i.val < st.regs.val.length), st.regs.val[i.val].1 ≠ r),
      (do
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok { st with regs := v }) = ok st' →
      Sorted st'.regs.val ∧ st' = { st with regs := st'.regs } ∧
      ∀ r' y, RegHolds st' r' y ↔ (r' = r.val ∧ y = x.val) ∨ (r' ≠ r.val ∧ RegHolds st r' y) := by
    intro hne h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    okc h
    obtain ⟨-, hvv⟩ := insert_pair_eq hv
    refine ⟨by show Sorted v.val; rw [hvv]; exact sorted_insert hs lb hne, rfl, fun r' y => ?_⟩
    have noR : ∀ e ∈ st.regs.val, e.1.val ≠ r.val := by
      intro e he hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have := only_i j hj hr
      subst this
      exact hne hj (UScalar.eq_of_val_eq hr)
    unfold RegHolds
    show (∃ e ∈ v.val, _) ↔ _
    rw [hvv]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      rcases List.mem_append.mp he with m | m
      · have m' := List.mem_of_mem_take m
        exact Or.inr ⟨fun e' => noR e m' (by rw [h1, e']), e, m', h1, h2⟩
      · rcases List.mem_cons.mp m with m | m
        · subst m; exact Or.inl ⟨h1.symm, h2.symm⟩
        · have m' := List.mem_of_mem_drop m
          exact Or.inr ⟨fun e' => noR e m' (by rw [h1, e']), e, m', h1, h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨-, e, he, h1, h2⟩)
      · exact ⟨(r, x), by simp, rfl, rfl⟩
      · refine ⟨e, ?_, h1, h2⟩
        rw [← List.take_append_drop i.val st.regs.val] at he
        rcases List.mem_append.mp he with m | m
        · exact List.mem_append_left _ m
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
  try dsimp only at h
  split at h
  · rename_i hil
    obtain ⟨⟨k, v⟩, hidx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, hkv⟩ := vidx_ok _ _ _ hidx
    change (if k = r then _ else _) = _ at h
    split at h
    · rename_i hk
      obtain ⟨⟨⟨k3, _⟩, back⟩, hbk, h⟩ := (bind_eq_ok _ _ _).mp h
      okc h
      obtain ⟨-, hset⟩ := vec_index_mut_ok hbk
      have hk3 : k3 = st.regs.val[i.val].1 := by
        rw [alloc.vec.Vec.index_mut_slice_index] at hbk
        unfold alloc.vec.Vec.index_mut_usize at hbk
        obtain ⟨y, hy, hbk⟩ := (bind_eq_ok _ _ _).mp hbk
        have hy' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) st.regs i = ok y := by
          rw [alloc.vec.Vec.index_slice_index]; exact hy
        obtain ⟨_, hyv⟩ := vidx_ok _ _ _ hy'
        have e := Result.ok_injective hbk
        simp only [Prod.mk.injEq] at e
        rw [← hyv, e.1]
      have hir : st.regs.val[i.val].1 = r := by rw [← hk, ← hkv]
      refine ⟨?_, rfl, fun r' y => ?_⟩
      · show Sorted (back (k3, x)).val
        rw [hset, hk3, hir]; exact sorted_set hs hl hir
      · unfold RegHolds
        show (∃ e ∈ (back (k3, x)).val, _) ↔ _
        rw [hset, hk3, hir]
        constructor
        · rintro ⟨e, he, h1, h2⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          simp only [List.length_set] at hj
          rw [List.getElem_set] at h1 h2
          split at h1
          · rename_i hij
            subst hij
            rw [if_pos rfl] at h2
            exact Or.inl ⟨h1.symm, h2.symm⟩
          · rename_i hij
            refine Or.inr ⟨fun e' => hij (only_i j hj (by rw [h1, e'])).symm, _,
              List.getElem_mem hj, h1, ?_⟩
            rw [if_neg hij] at h2; exact h2
        · rintro (⟨rfl, rfl⟩ | ⟨hne, e, he, h1, h2⟩)
          · exact ⟨(r, x), List.mem_set hl _, rfl, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
            have hij : i.val ≠ j := by
              intro e; subst e; exact hne (by rw [← h1, hir])
            refine ⟨st.regs.val[j], ?_, h1, h2⟩
            have : (st.regs.val.set i.val (r, x))[j]'(by simpa using hj) = st.regs.val[j] := by
              rw [List.getElem_set, if_neg hij]
            rw [← this]; exact List.getElem_mem _
    · rename_i hk
      exact ins (fun _ e => hk (by rw [← e, ← hkv])) h
  · rename_i hil
    exact ins (fun hil' => absurd (by scalar_tac : i.val < st.regs.val.length) (by
      simp [alloc.vec.Vec.len] at hil; omega)) h

/-! ## Fresh nodes -/

/-- Every `Fresh k` in the arena has `k ≤ ar.fresh` (`fresh` counts up). -/
def FreshBound (ar : Arena) : Prop :=
  ∀ n ∈ ar.nodes.val, ∀ k, n = .Fresh k → k.val ≤ ar.fresh.val

/-- **`fresh_new`**: without overflow, `fresh` pushes `Fresh k` at index `len` with
`k = ar.fresh + 1`, a `Fresh` index not in the arena (under `FreshBound`), and keeps `FreshBound`. -/
theorem fresh_new {ar ar' : Arena} {id : U32} (fb : FreshBound ar)
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) ∧
    FreshBound ar' ∧
    (ar'.overflow = false →
      id.val = ar.nodes.val.length ∧ ar'.nodes.val = ar.nodes.val ++ [.Fresh ar'.fresh] ∧
      ar'.fresh.val = ar.fresh.val + 1 ∧ (∀ n ∈ ar.nodes.val, n ≠ .Fresh ar'.fresh)) := by
  unfold ssa_sym.sym.Arena.impl.fresh at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = ar.fresh.val + 1 := by
    have := UScalar.add_equiv ar.fresh 1#u32
    rw [hi] at this; simp at this; omega
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
  have hi2' := (Result.ok_injective hi2).symm
  subst hi2'
  try dsimp only at h
  split at h
  · okc h
    refine ⟨List.prefix_refl _, fun _ => rfl, fun n hn k hk => ?_, fun hc => by simp at hc⟩
    have := fb n hn k hk
    simp only; omega
  · obtain ⟨id', hid, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have hidv : id'.val = ar.nodes.val.length := by
      have e := Result.ok_injective hid
      rw [← e]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    okc h
    have hv' := push_ok _ _ _ hv
    refine ⟨by show ar.nodes.val <+: v.val; rw [hv']; exact List.prefix_append _ _,
      fun ho => ho, fun n hn k hk => ?_, fun _ => ⟨hidv, hv', hiv, fun n hn e => ?_⟩⟩
    · show k.val ≤ i.val
      change n ∈ v.val at hn
      rw [hv'] at hn
      rcases List.mem_append.mp hn with m | m
      · have := fb n m k hk; omega
      · have := List.mem_singleton.mp m
        rw [this] at hk
        cases hk; exact Nat.le_refl _
    · have := fb n hn i e
      omega

/-- `intern` keeps `FreshBound` when the node it may add is not a `Fresh` above the counter. -/
theorem intern_freshBound {ar ar' : Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (fb : FreshBound ar) (hn : ∀ k, n = .Fresh k → k.val ≤ ar.fresh.val)
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) : FreshBound ar' := by
  have nodes := BeamcProofs.CertCheck.ArenaFacts.intern_nodes h
  intro m hm k hk
  rw [nodes.2] at *
  rcases nodes.1 with e | e
  · rw [e] at hm; exact fb m hm k hk
  · rw [e] at hm
    rcases List.mem_append.mp hm with m' | m'
    · exact fb m m' k hk
    · rw [List.mem_singleton.mp m'] at hk; exact hn k hk

end BeamcProofs.CertCheck.RegFile
