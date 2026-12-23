import BeamcProofs.CertCheck.RegRoles
import BeamcProofs.CertCheck.ValUniq
import BeamcProofs.CertCheck.ApplyGc
import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.Opt.Interf.Base

/-!
# `val_keys_distinct` gives `ValUniq` (VAL-UNIQ; B3)

`arena_facts_ok` ends with `val_keys_distinct`: a pass over the arena with a bitmap of the `Val` keys met
so far, refusing a key met twice (or above `MAX_NODES`). An accepting run has no two `Val` nodes with one
key (`valUniq_of_check`), so neither has any earlier arena of the run (`ValUniq.of_prefix`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ValKeys

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcCore.Opt.InterfProofs (bit wordAt wordAt_set mask_spec bit_or bit_and bit_zero spec_iff_ok)
open BeamcProofs.CertCheck.Walk (ValUniq)

/-- Key `k` is marked in the bitmap. -/
def Marked (bits : List U64) (k : Nat) : Prop := bit (wordAt bits (k / 64)) (k % 64) = true

theorem marked_set {bits : List U64} {k : Nat} (hk : k / 64 < bits.length) {x m : U64}
    (hx : x = bits[k / 64]) (hm : ∀ j, bit m j = decide (j = k % 64)) :
    Marked (bits.set (k / 64) (x ||| m)) k ∧
      ∀ j, Marked bits j → Marked (bits.set (k / 64) (x ||| m)) j := by
  have hw : wordAt bits (k / 64) = x := by
    rw [hx]; simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  constructor
  · unfold Marked
    rw [wordAt_set, ite_eq_left ⟨rfl, hk⟩, bit_or, hm]; simp
  · intro j hj
    unfold Marked at hj ⊢
    rw [wordAt_set]
    split
    · rename_i h
      rw [h.1, hw] at hj
      rw [bit_or, hj]; rfl
    · exact hj

/-- What the loop knows after `n` nodes: their `Val` keys are marked and pairwise distinct. -/
def Inv (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (bits : List U64) (n : Nat) : Prop :=
  (∀ (j : Nat) (k : U32), j < n → ar.nodes.val[j]? = some (.Val k) → Marked bits k.val) ∧
    ∀ (i j : Nat) (k : U32), i < n → j < n → ar.nodes.val[i]? = some (.Val k) →
      ar.nodes.val[j]? = some (.Val k) → i = j

/-- A node that is no `Val` leaves the bitmap. -/
theorem Inv.skip {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {bits : List U64} {n : Nat}
    {nd : BeamcCore.Opt.ssa_sym.sym.Node} (h : Inv ar bits n) (hn : ar.nodes.val[n]? = some nd)
    (hv : ∀ k, nd ≠ .Val k) : Inv ar bits (n + 1) := by
  have ne : ∀ (j : Nat) (k : U32), j < n + 1 → ar.nodes.val[j]? = some (.Val k) → j < n := by
    intro j k hj hk
    rcases Nat.lt_or_ge j n with h1 | h1
    · exact h1
    · have : j = n := by omega
      subst this
      rw [hn] at hk
      exact absurd (Option.some.inj hk) (hv k)
  exact ⟨fun j k hj hk => h.1 j k (ne j k hj hk) hk,
    fun i j k hi hj h1 h2 => h.2 i j k (ne i k hi h1) (ne j k hj h2) h1 h2⟩

/-- A new key, marked now. -/
theorem Inv.add {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {bits bits' : List U64} {n : Nat} {key : U32}
    (h : Inv ar bits n) (hn : ar.nodes.val[n]? = some (.Val key)) (new : ¬ Marked bits key.val)
    (mk : Marked bits' key.val) (keep : ∀ j, Marked bits j → Marked bits' j) : Inv ar bits' (n + 1) := by
  have at_n : ∀ (j : Nat) (k : U32), j < n + 1 → ar.nodes.val[j]? = some (.Val k) →
      j < n ∨ (j = n ∧ k = key) := by
    intro j k hj hk
    rcases Nat.lt_or_ge j n with h1 | h1
    · exact .inl h1
    · have : j = n := by omega
      subst this
      rw [hn] at hk
      cases hk
      exact .inr ⟨rfl, rfl⟩
  refine ⟨fun j k hj hk => ?_, fun i j k hi hj h1 h2 => ?_⟩
  · rcases at_n j k hj hk with hl | ⟨-, rfl⟩
    · exact keep _ (h.1 j k hl hk)
    · exact mk
  · rcases at_n i k hi h1 with hl | ⟨rfl, rfl⟩ <;> rcases at_n j _ hj h2 with hl' | ⟨rfl, he⟩
    · exact h.2 i j k hl hl' h1 h2
    · subst he; exact absurd (h.1 i _ hl h1) new
    · exact absurd (h.1 j _ hl' h2) new
    · rfl

set_option maxHeartbeats 1000000 in
theorem loop_uniq {mx : Usize} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {bits : alloc.vec.Vec U64}
    (h : certcheck_mach.val_keys_distinct_loop mx ar bits true 0#usize = ok true) : ValUniq ar := by
  unfold certcheck_mach.val_keys_distinct_loop at h
  refine loop_success
    (fun (x : alloc.vec.Vec U64 × Bool × Usize) =>
      certcheck_mach.val_keys_distinct_loop.body mx ar x.1 x.2.1 x.2.2)
    (fun x => x.2.1 = true → Inv ar x.1.val x.2.2.val) (fun y => y = true → ValUniq ar) ?_ ?_
    (bits, true, 0#usize) true
    (fun _ => ⟨fun j k hj => by simp at hj, fun i j k hi => by simp at hi⟩) h rfl
  · rintro ⟨bs, o, i⟩ x' hI step
    unfold certcheck_mach.val_keys_distinct_loop.body at step
    dsimp only at step hI
    split at step
    · split at step
      · rename_i ho
        subst ho
        have hI := hI rfl
        obtain ⟨nd, hnd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hlt, hne⟩ := vidx_ok _ _ _ hnd
        have hn : ar.nodes.val[i.val]? = some nd := by rw [hne]; exact List.getElem?_eq_getElem hlt
        obtain ⟨⟨bs1, o1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
        show o1 = true → Inv ar bs1.val i3.val
        rw [hi3v]
        have same : (∀ k, nd ≠ .Val k) →
            (ok (bs, true) : Result (alloc.vec.Vec U64 × Bool)) = ok (bs1, o1) →
            o1 = true → Inv ar bs1.val (i.val + 1) := by
          intro hv hb _
          have e := Result.ok_injective hb
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, -⟩ := e
          exact hI.skip hn hv
        cases nd with
        | Val key =>
          simp only at hb
          obtain ⟨kk, hkk, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have hkv : kk.val = key.val := by
            rw [← Result.ok_injective hkk]; exact BeamcProofs.Ssa.cast_usize key
          split at hb
          · have e := Result.ok_injective hb
            simp only [Prod.mk.injEq] at e
            obtain ⟨-, rfl⟩ := e
            intro hc; cases hc
          · obtain ⟨w, hw, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨m, hm, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨i4, h4, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨i5, h5, hb⟩ := (bind_eq_ok _ _ _).mp hb
            have hwv : w.val = key.val / 64 := by
              obtain ⟨w', hw', hv⟩ := (spec_iff_ok _ _).1 (Usize.div_spec kk (y := 64#usize) (by simp))
              rw [hw] at hw'
              rw [Result.ok_injective hw', ← hkv]; simpa using hv
            have hrv : r.val = key.val % 64 := by
              obtain ⟨r', hr', hv⟩ := (spec_iff_ok _ _).1 (Usize.rem_spec kk (y := 64#usize) (by simp))
              rw [hr] at hr'
              rw [Result.ok_injective hr', ← hkv]; simpa using hv
            obtain ⟨m', hm', mb⟩ := mask_spec r (by rw [hrv]; exact Nat.mod_lt _ (by omega))
            rw [hm] at hm'
            obtain rfl := Result.ok_injective hm'
            rw [hrv] at mb
            obtain ⟨hl4, e4⟩ := vidx_ok _ _ _ h4
            have hl : key.val / 64 < bs.val.length := by rw [← hwv]; exact hl4
            have e4' : i4 = bs.val[key.val / 64] := by rw [e4]; congr 1
            split at hb
            · have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨-, rfl⟩ := e
              intro hc; cases hc
            · rename_i hz
              have hz' : i5 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
              have new : ¬ Marked bs.val key.val := by
                intro hmk
                unfold Marked at hmk
                have hwd : wordAt bs.val (key.val / 64) = i4 := by
                  rw [e4']; simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
                rw [hwd] at hmk
                have h5' : i4 &&& m = i5 := Result.ok_injective h5
                have hb5 := bit_and i4 m (key.val % 64)
                rw [h5', hz', bit_zero, hmk, mb] at hb5
                simp at hb5
              obtain ⟨⟨i6, back⟩, hmx, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨i7, h7, hb⟩ := (bind_eq_ok _ _ _).mp hb
              have e := Result.ok_injective hb
              simp only [Prod.mk.injEq] at e
              obtain ⟨rfl, -⟩ := e
              obtain ⟨hl6, e6, hset⟩ := BeamcProofs.CertCheck.ApplyGc.vec_index_mut_ok' hmx
              have h7' : i6 ||| m = i7 := Result.ok_injective h7
              have e6' : i6 = bs.val[key.val / 64] := by
                have : i6 = bs.val[w.val] := e6
                rw [this]; congr 1
              obtain ⟨mk, keep⟩ := marked_set hl e6' mb
              intro _
              have hs : (back i7).val = bs.val.set (key.val / 64) (i6 ||| m) := by
                rw [h7', ← hwv]; exact hset i7
              rw [hs]
              exact hI.add hn new mk keep
        | _ => exact same (by intro k hk; cases hk) hb
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨bs, o, i⟩ y hI step
    unfold certcheck_mach.val_keys_distinct_loop.body at step
    dsimp only at step hI
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i ho
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact fun hc => absurd hc ho
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro ho a b k ha hb
      have hlen : ¬ i.val < ar.nodes.val.length := by
        intro hl; apply hge; simpa [alloc.vec.Vec.len] using hl
      have la := (List.getElem?_eq_some_iff.mp ha).1
      have lb := (List.getElem?_eq_some_iff.mp hb).1
      exact (hI ho).2 a b k (by omega) (by omega) ha hb

/-- **`val_keys_distinct` accepted: one `Val` node per key.** -/
theorem valUniq_of_keys {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.val_keys_distinct ar = ok true) : ValUniq ar := by
  unfold certcheck_mach.val_keys_distinct at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  exact loop_uniq h

/-- **`arena_facts_ok` accepted: `ValUniq`** of that arena (VAL-UNIQ). -/
theorem valUniq_of_check {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.arena_facts_ok ar = ok true) : ValUniq ar := by
  unfold certcheck_mach.arena_facts_ok at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact valUniq_of_keys h
    · cases Result.ok_injective h

end BeamcProofs.CertCheck.ValKeys
