/-
`META-V3-BIND`, proved for the framing: the driver's content-addressed cache entries are
`body ‖ d` with `d = H(tag, key, body)`, built by `cachebind::bind` and read only through
`cachebind::check_bound` (`crates/beamc-core/src/cachebind.rs`, extracted as the `cachebind`
slice, `proofs/BeamcCore/CacheBind/Funs.lean`).

* `check_bound_sound`: when `check_bound` accepts `bytes` with body length `n`, the bytes are
  exactly 32 longer than the body and their last 32 bytes are the digest `H` computes for
  `(tag, key, bytes, n)`; this holds for every digest instance `H`.
* `bind_ok`: what `bind` stores is the body followed by the digest `H` computes for the body
  (`(tag, key, body, body length)`), for every digest instance.

That an accepted body is the one stored under `key` then rests on `TCB-SHA256` (collision
resistance of the driver's instance) and `TCB-CACHE-DIR` (only beamc writes the cache).
-/
import BeamcCore.CacheBind.Funs
import BeamcProofs.ScalarEval

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.Cache
open beamc_core

/-! ## Results, loops and indexing -/

theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

/-- Partial-correctness induction for a loop, from `= ok` (strong induction on a measure that
every `cont` step decreases). -/
theorem loop_ind {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat) (I : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ x, I x → (∀ y, body x = ok (done y) → Q y) ∧
      (∀ x', body x = ok (cont x') → I x' ∧ μ x' < μ x)) :
    ∀ x y, I x → loop body x = ok y → Q y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl
    rw [loop.eq_1] at hl
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    cases r with
    | done z => simp at hl; subst hl; exact (hstep x hx).1 z hr
    | cont x' =>
      simp only at hl
      obtain ⟨hi, hμ⟩ := (hstep x hx).2 x' hr
      exact ih (μ x') (h ▸ hμ) x' rfl y hi hl

theorem sidx_ok {α} (v : Slice α) (i : Std.Usize) (x : α) (h : Slice.index_usize v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : v.val.length ≤ i.val)] at hy
    refine ⟨hi, ?_⟩
    simp [List.getElem?_eq_getElem hi] at hy; exact hy.symm

theorem aidx_ok {α} {n : Std.Usize} (v : Array α n) (i : Std.Usize) (x : α)
    (h : Array.index_usize v i = ok x) : ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < v.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : v.val.length ≤ i.val)] at hy
    refine ⟨hi, ?_⟩
    simp [List.getElem?_eq_getElem hi] at hy; exact hy.symm

theorem push_ok {α} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

theorem add_ok (x y z : Std.Usize) (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this; simp at this; exact this.2.1

theorem sub_ok (x y z : Std.Usize) (h : x - y = ok z) : z.val = x.val - y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this; simp at this; have e := this.2.1; omega

theorem digest_len : cachebind.DIGEST_LEN.val = 32 := by
  unfold cachebind.DIGEST_LEN; rfl

theorem lt_len (i : Std.Usize) : i < cachebind.DIGEST_LEN ↔ i.val < 32 := by
  rw [← digest_len]; exact Iff.rfl

/-! ## `tail_matches` -/

/-- The bytes at `at + j` and the digest's byte `j` agree. -/
def TailAgrees (bytes : Slice Std.U8) («at» : Std.Usize) (d : Array Std.U8 32#usize) (j : Nat) :
    Prop :=
  ∃ hb : «at».val + j < bytes.val.length, ∃ hd : j < d.val.length,
    bytes.val[«at».val + j] = d.val[j]

theorem tail_matches_true (bytes : Slice Std.U8) («at» : Std.Usize) (d : Array Std.U8 32#usize)
    (h : cachebind.tail_matches bytes «at» d = ok true) :
    ∀ j, j < 32 → TailAgrees bytes «at» d j := by
  unfold cachebind.tail_matches cachebind.tail_matches_loop at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => 32 - z.2.val)
    (fun z => z.2.val ≤ 32 ∧ (z.1 = true → ∀ j, j < z.2.val → TailAgrees bytes «at» d j))
    (fun r => r = true → ∀ j, j < 32 → TailAgrees bytes «at» d j) ?_ (true, 0#usize) true
    ⟨by simp, fun _ j hj => by simp at hj⟩ h rfl
  rintro ⟨ok1, i⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv ⊢
  simp only [cachebind.tail_matches_loop.body]
  by_cases hlt : i < cachebind.DIGEST_LEN
  · have hi : i.val < 32 := (lt_len i).1 hlt
    simp only [hlt, ite_true]
    refine ⟨fun y hy => ?_, fun x' hx => ?_⟩
    · -- a step with `i < 32` never stops
      simp only [bind_eq_ok] at hy
      obtain ⟨i1, _, i2, _, i3, _, ok2, h4, i4, _, h6⟩ := hy
      simp at h6
    · simp only [bind_eq_ok] at hx
      obtain ⟨i1, h1, i2, h2, i3, h3, ok2, h4, i4, h5, h6⟩ := hx
      simp at h6; subst h6
      dsimp only
      have v1 := add_ok _ _ _ h1
      obtain ⟨hb, e2⟩ := sidx_ok _ _ _ h2
      obtain ⟨hd, e3⟩ := aidx_ok _ _ _ h3
      have v4 := add_ok _ _ _ h5
      simp at v4
      refine ⟨⟨by omega, fun hok j hj => ?_⟩, by omega⟩
      have hok' : ok1 = true ∧ i2 = i3 := by
        by_cases hne : (i2 != i3) = true
        · simp [hne] at h4; subst h4; simp at hok
        · simp [hne] at h4; subst h4
          refine ⟨hok, ?_⟩
          by_contra hc
          exact hne (by simp [bne, hc])
      by_cases hji : j < i.val
      · exact hinv hok'.1 j hji
      · have hj' : j = i.val := by omega
        subst hj'
        refine ⟨by rw [← v1]; exact hb, hd, ?_⟩
        rw [← e3, ← hok'.2, e2]
        simp only [v1]
  · have hi : ¬ i.val < 32 := fun h' => hlt ((lt_len i).2 h')
    simp only [hlt, ite_false]
    refine ⟨fun y hy => ?_, fun x' hx => ?_⟩
    · simp at hy; subst hy
      intro hok j hj
      exact hinv hok j (by omega)
    · simp at hx

/-! ## `check_bound` -/

/-- **Soundness of the binding check**: if `check_bound` accepts `bytes` with body length `n`,
then `bytes` is the body followed by exactly the 32 bytes the digest instance computes for
`(tag, key, bytes, n)`. -/
theorem check_bound_sound {H : Type} (inst : cachebind.EntryDigest H) (h : H)
    (tag : Slice Std.U8) (key : Array Std.U8 32#usize) (bytes : Slice Std.U8) (n : Std.Usize)
    (hc : cachebind.check_bound inst h tag key bytes = ok (some n)) :
    n.val + 32 = bytes.val.length ∧
      ∃ d, inst.digest h tag key bytes n = ok d ∧ bytes.val.drop n.val = d.val := by
  unfold cachebind.check_bound at hc
  by_cases hlt : Slice.len bytes < cachebind.DIGEST_LEN
  · simp only [hlt, ite_true] at hc; simp at hc
  · simp only [hlt, ite_false] at hc
    simp only [bind_eq_ok] at hc
    obtain ⟨n1, h1, d, h2, b, h3, h4⟩ := hc
    have hge : 32 ≤ bytes.val.length := by
      have : ¬ (Slice.len bytes).val < 32 := fun h' => hlt ((lt_len _).2 h')
      simp at this; omega
    have v1 := sub_ok _ _ _ h1
    rw [digest_len] at v1; simp at v1
    cases b with
    | false => simp at h4
    | true =>
      simp at h4; subst h4
      refine ⟨by omega, d, h2, ?_⟩
      have ht := tail_matches_true bytes n1 d h3
      have hdl : d.val.length = 32 := by simp
      apply List.ext_getElem
      · simp [hdl]; omega
      · intro j hj1 hj2
        obtain ⟨hb, hd, e⟩ := ht j (by rw [hdl] at hj2; exact hj2)
        simp only [List.getElem_drop]
        exact e

/-! ## `bind` -/

/-- The bytes `bind` appends: the digest, after the body. -/
theorem bind_loop_ok (out : alloc.vec.Vec Std.U8) (d : Array Std.U8 32#usize) (w)
    (h : cachebind.bind_loop out d 0#usize = ok w) : w.val = out.val ++ d.val := by
  unfold cachebind.bind_loop at h
  have hdl : d.val.length = 32 := by simp
  refine loop_ind _ (fun (z : alloc.vec.Vec Std.U8 × Std.Usize) => 32 - z.2.val)
    (fun z => z.2.val ≤ 32 ∧ z.1.val = out.val ++ d.val.take z.2.val)
    (fun r => r.val = out.val ++ d.val) ?_ (out, 0#usize) w ⟨by simp, by simp⟩ h
  rintro ⟨o, i⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv ⊢
  simp only [cachebind.bind_loop.body]
  by_cases hlt : i < cachebind.DIGEST_LEN
  · have hi : i.val < 32 := (lt_len i).1 hlt
    simp only [hlt, ite_true]
    refine ⟨fun y hy => ?_, fun x' hx => ?_⟩
    · simp only [bind_eq_ok] at hy
      obtain ⟨_, _, _, _, _, _, h6⟩ := hy
      simp at h6
    · simp only [bind_eq_ok] at hx
      obtain ⟨x1, h1, o1, h2, i2, h3, h4⟩ := hx
      simp at h4; subst h4
      dsimp only
      obtain ⟨hd, e1⟩ := aidx_ok _ _ _ h1
      have e2 := push_ok _ _ _ h2
      have v3 := add_ok _ _ _ h3
      simp at v3
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simp only [e2, hinv, v3, e1, List.append_assoc]
      congr 1
      rw [List.take_succ_eq_append_getElem (by omega)]
  · have hi : ¬ i.val < 32 := fun h' => hlt ((lt_len i).2 h')
    simp only [hlt, ite_false]
    refine ⟨fun y hy => ?_, fun x' hx => ?_⟩
    · simp at hy; subst hy
      have : i.val = 32 := by omega
      rw [hinv, this]
      congr 1
      exact List.take_of_length_le (by omega)
    · simp at hx

/-- **`bind` output**: the body followed by the digest of the body. -/
theorem bind_ok {H : Type} (inst : cachebind.EntryDigest H) (h : H) (tag : Slice Std.U8)
    (key : Array Std.U8 32#usize) (out w : alloc.vec.Vec Std.U8)
    (hb : cachebind.bind inst h tag key out = ok w) :
    ∃ d, inst.digest h tag key (alloc.vec.Vec.deref out) (alloc.vec.Vec.len out) = ok d ∧
      w.val = out.val ++ d.val := by
  unfold cachebind.bind at hb
  simp only [bind_eq_ok] at hb
  obtain ⟨d, h1, h2⟩ := hb
  exact ⟨d, h1, bind_loop_ok out d w h2⟩

end BeamcProofs.Cache
