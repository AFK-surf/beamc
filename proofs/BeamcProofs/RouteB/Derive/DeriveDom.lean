import BeamcProofs.RouteB.Derive.WordTransfer
import BeamcProofs.CertCheck.Tactics
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.Opt.EscapeLoop

/-! # The extracted word domain (`certcheck_derive.Dom`, `dom_of`, `reduce`, `meet`) is sound (B3)

`absD` reads an extracted `Dom` (`U64` / `I64` fields) as the value-level `D` (`.bv` / `.val`).
`DomsOk ρ st`: every `(n, d)` of `st.doms` holds `ρ n`; `ExOk ρ st`: every excluded point
`(n, k)` of `st.ex` is not `ρ n`. Under them, `dom_of` reads a domain holding `ρ n`, `reduce`
keeps `γ`, and `meet` with a domain holding `ρ n` keeps `DomsOk` and never sets `bottom`.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- The value-level reading of an extracted domain. -/
def absD (d : certcheck_derive.Dom) : D := ⟨d.z.bv, d.o.bv, d.slo.val, d.shi.val, d.ulo.val, d.uhi.val⟩

/-- `ρ n` is in every domain recorded for `n`. -/
def DomsOk (ρ : Nat → BitVec 64) (st : certcheck_derive.St) : Prop :=
  ∀ p ∈ st.doms.val, (absD p.2).gam (ρ p.1.val)

/-- No excluded point is the word. -/
def ExOk (ρ : Nat → BitVec 64) (st : certcheck_derive.St) : Prop :=
  ∀ p ∈ st.ex.val, ρ p.1.val ≠ p.2.bv

private theorem vec_index_ok' {α} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e] at h
  rcases hx : v.val[i.val]? with _ | y
  · rw [hx] at h; simp at h
  · rw [hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

theorem u64_val (x : U64) : x.val = (UScalar.bv x).toNat := rfl
theorem i64_val (x : I64) : x.val = (IScalar.bv x).toInt := rfl

/-! ## `top`, `exact`, `dom_of` -/

theorem top_absD {d : certcheck_derive.Dom} (h : certcheck_derive.top = ok d) : absD d = D.top := by
  unfold certcheck_derive.top at h
  ok_inj h; subst h
  simp only [absD, D.top]
  congr 1 <;> first | rfl | decide | (simp; decide) | simp

theorem top_gam {d : certcheck_derive.Dom} (h : certcheck_derive.top = ok d) (x : BitVec 64) :
    (absD d).gam x := by
  rw [top_absD h]; exact D.top_gam x

theorem exact_gam {k : U64} {d : certcheck_derive.Dom} (h : certcheck_derive.exact k = ok d) :
    (absD d).gam k.bv := by
  unfold certcheck_derive.exact at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi; ok_inj hi; subst hi
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi2; ok_inj hi2; subst hi2
  ok_inj h; subst h
  have e : (UScalar.hcast .I64 k).val = k.bv.toInt := by
    rw [i64_val, UScalar.hcast_bv_eq]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := KB.exact k.bv
    simpa [absD] using this
  all_goals simp only [absD, e, u64_val, U64.bv]; omega

/-- `dom_of`'s loop: the domain it returns holds `ρ n` (the start one, or a recorded one). -/
theorem dom_of_loop_gam {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {n : U32}
    {d r : certcheck_derive.Dom} {i : Usize} (hd : DomsOk ρ st) (h0 : (absD d).gam (ρ n.val))
    (h : certcheck_derive.dom_of_loop st n d i = ok r) : (absD r).gam (ρ n.val) := by
  unfold certcheck_derive.dom_of_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : certcheck_derive.Dom × Usize) => (absD s.1).gam (ρ n.val))
    (fun (r : certcheck_derive.Dom) => (absD r).gam (ρ n.val)) ?_ ?_ _ _ h0 h
  · rintro ⟨d1, i1⟩ ⟨d2, i2⟩ inv hb
    unfold certcheck_derive.dom_of_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · obtain ⟨p, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨hlt, rfl⟩ := vec_index_ok' hp
      obtain ⟨d3, hd3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
      obtain ⟨rfl, rfl⟩ := hb
      split at hd3
      · rename_i he
        ok_inj hd3; subst hd3
        have := hd _ (List.getElem_mem hlt)
        simp only [List.get_eq_getElem] at he
        rw [he] at this; exact this
      · ok_inj hd3; subst hd3; exact inv
    · ok_inj hb
  · rintro ⟨d1, i1⟩ r inv hb
    unfold certcheck_derive.dom_of_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · obtain ⟨p, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨d3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
    · ok_inj hb; subst hb; exact inv

/-- `node_in` reads the arena's node, or `Fresh NONE` for an id outside it. -/
theorem node_in_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {x : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : certcheck_derive.node_in ar n = ok x) :
    ar.nodes.val[n.val]? = some x ∨ x = .Fresh ssa_sym.sym.NONE := by
  unfold certcheck_derive.node_in at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact .inl (BeamcProofs.CertCheck.ArenaOk.get_ok h)
  · ok_inj h; subst h; exact .inr rfl

/-- `imm_in` finds a constant only at an `Imm` node of the arena. -/
theorem imm_in_some {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {k : U64}
    (ho : certcheck_derive.imm_in ar n = ok (some k)) : ar.nodes.val[n.val]? = some (.Imm k) := by
  unfold certcheck_derive.imm_in at ho
  obtain ⟨m, hm, ho⟩ := (bind_eq_ok _ _ _).mp ho
  cases m <;> simp at ho
  subst ho
  rcases node_in_ok hm with hg | hg
  · exact hg
  · cases hg

/-- **`dom_of`** reads a domain holding `ρ n` (an `Imm k` node's word is `k`: `PathVal.imm`;
an id outside the arena is top). -/
theorem dom_of_gam {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_derive.St} {n : U32} {d : certcheck_derive.Dom} (hd : DomsOk ρ st)
    (himm : ∀ k, ar.nodes.val[n.val]? = some (.Imm k) → ρ n.val = k.bv)
    (h : certcheck_derive.dom_of ar st n = ok d) : (absD d).gam (ρ n.val) := by
  unfold certcheck_derive.dom_of at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
      exact dom_of_loop_gam hd (top_gam ht _) h
    | some k =>
      rw [himm k (imm_in_some ho)]; exact exact_gam h
  · exact top_gam h _

/-! ## `is_excluded` -/

theorem is_excluded_mem {st : certcheck_derive.St} {n : U32} {k : U64}
    (h : certcheck_derive.is_excluded st n k = ok true) : (n, k) ∈ st.ex.val := by
  unfold certcheck_derive.is_excluded certcheck_derive.is_excluded_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : Bool × Usize) => s.1 = true → (n, k) ∈ st.ex.val)
    (fun (r : Bool) => r = true → (n, k) ∈ st.ex.val) ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨f, i⟩ ⟨f', i'⟩ inv hb
    unfold certcheck_derive.is_excluded_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · ok_inj hb
      · obtain ⟨p, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hlt, hpe⟩ := vec_index_ok' hp
        obtain ⟨f1, hf1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i4, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl⟩ := hb
        intro ht
        split at hf1
        · rename_i he
          ok_inj hf1
          have hk : p.2 = k := by subst hf1; simpa using ht
          have hm := List.getElem_mem hlt
          rw [← hpe] at hm
          have : p = (n, k) := by
            obtain ⟨a, b⟩ := p; simp only at he hk; subst he; subst hk; rfl
          rw [← this]; exact hm
        · ok_inj hf1; subst hf1; cases ht
    · ok_inj hb
  · rintro ⟨f, i⟩ r inv hb
    unfold certcheck_derive.is_excluded_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · ok_inj hb; subst hb; exact inv
      · obtain ⟨p, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨f1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i4, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
    · ok_inj hb; subst hb; exact inv

theorem not_excluded {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {n : U32} {k : U64}
    (hx : ExOk ρ st) (h : certcheck_derive.is_excluded st n k = ok true) : ρ n.val ≠ k.bv :=
  hx _ (is_excluded_mem h)

/-! ## `dom_empty` -/

theorem dom_empty_false {d : certcheck_derive.Dom} {x : BitVec 64} (hx : (absD d).gam x)
    (h : certcheck_derive.dom_empty d = ok true) : False := by
  unfold certcheck_derive.dom_empty at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi; ok_inj hi; subst hi
  apply D.empty_not_gam (d := absD d) (x := x) _ hx
  split at h
  · rename_i hz
    left
    intro e
    simp only [absD] at e
    have e' : d.z &&& d.o = 0#u64 := (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using e)
    rw [e'] at hz; simp at hz
  · split at h
    · rename_i hs; right; left; simp only [absD]; scalar_tac
    · ok_inj h; right; right; simp only [absD]
      have : d.uhi < d.ulo := by simpa using h
      rw [UScalar.lt_equiv] at this; exact this

theorem dom_empty_ok {d : certcheck_derive.Dom} {x : BitVec 64} {b : Bool} (hx : (absD d).gam x)
    (h : certcheck_derive.dom_empty d = ok b) : b = false := by
  cases b
  · rfl
  · exact (dom_empty_false hx h).elim

/-! ## `reduce` -/

theorem hcastU_bv (i : I64) : (IScalar.hcast .U64 i).bv = i.bv := by
  rw [IScalar.hcast_bv_eq]; simp

theorem hcastU_val {i : I64} (h : 0 ≤ i.val) : ((IScalar.hcast .U64 i).val : Int) = i.val := by
  rw [u64_val, hcastU_bv, i64_val] at *
  exact (toInt_eq_toNat_of_nonneg h).symm

theorem hcastI_val {u : U64} (h : u.val ≤ 2 ^ 63 - 1) : (UScalar.hcast .I64 u).val = u.val := by
  rw [UScalar.hcast_val_eq]
  show Int.bmod (u.val : Int) (2 ^ 64) = u.val
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem ne_of_excl_i {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {n : U32} {i : I64}
    (hx : ExOk ρ st) (h : certcheck_derive.is_excluded st n (IScalar.hcast .U64 i) = ok true) :
    (ρ n.val).toInt ≠ i.val := by
  intro e
  apply not_excluded hx h
  show ρ n.val = UScalar.bv (IScalar.hcast .U64 i)
  rw [hcastU_bv]
  exact BitVec.eq_of_toInt_eq (by rw [e, i64_val])

theorem ne_of_excl_u {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {n : U32} {k : U64}
    (hx : ExOk ρ st) (h : certcheck_derive.is_excluded st n k = ok true) :
    (ρ n.val).toNat ≠ k.val := by
  intro e
  exact not_excluded hx h (BitVec.eq_of_toNat_eq (by rw [e, u64_val]))

/-- Bounds `[a, b]` (signed) and `[c, e]` (unsigned) hold the word `x`. -/
def Bnds (x : BitVec 64) (a b : I64) (c e : U64) : Prop :=
  a.val ≤ x.toInt ∧ x.toInt ≤ b.val ∧ c.val ≤ x.toNat ∧ x.toNat ≤ e.val

theorem i64_add1 {i r : I64} (h : i + 1#i64 = ok r) : r.val = i.val + 1 := by
  have e := IScalar.add_equiv i 1#i64; rw [h] at e; simp at e; omega

theorem i64_sub1 {i r : I64} (h : i - 1#i64 = ok r) : r.val = i.val - 1 := by
  have e := IScalar.sub_equiv i 1#i64; rw [h] at e; simp at e; omega

theorem u64_add1 {i r : U64} (h : i + 1#u64 = ok r) : r.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#u64; rw [h] at e; simp at e; omega

theorem u64_sub1 {i r : U64} (h : i - 1#u64 = ok r) : r.val = i.val - 1 := by
  have e := UScalar.sub_equiv i 1#u64; rw [h] at e; simp at e; omega

set_option maxHeartbeats 4000000 in
/-- `reduce`'s loop: excluded points move the ends inward, keeping the word inside. -/
theorem reduce_loop_ok {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {n : U32}
    (hx : ExOk ρ st) {a b : I64} {c e : U64} {mv : Usize} {mvd : Bool}
    {r : certcheck_derive.St × I64 × I64 × U64 × U64} (h0 : Bnds (ρ n.val) a b c e)
    (h : certcheck_derive.reduce_loop st n a b c e mv mvd = ok r) :
    r.1 = st ∧ Bnds (ρ n.val) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 := by
  unfold certcheck_derive.reduce_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : I64 × I64 × U64 × U64 × Usize × Bool) => Bnds (ρ n.val) s.1 s.2.1 s.2.2.1 s.2.2.2.1)
    (fun (r : certcheck_derive.St × I64 × I64 × U64 × U64) =>
      r.1 = st ∧ Bnds (ρ n.val) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) ?_ ?_ _ _ h0 h
  · rintro ⟨a, b, c, e, mv, mvd⟩ s' inv hb
    unfold certcheck_derive.reduce_loop.body at hb
    dsimp only at hb inv
    obtain ⟨A1, A2, C1, C2⟩ := inv
    split at hb
    · split at hb
      · obtain ⟨p1, hp1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨a', mv1⟩ := p1
        have H1 : a'.val ≤ (ρ n.val).toInt := by
          split at hp1
          · obtain ⟨k, hk, hp1⟩ := (bind_eq_ok _ _ _).mp hp1
            simp only [lift] at hk; ok_inj hk; subst hk
            obtain ⟨bx, hbx, hp1⟩ := (bind_eq_ok _ _ _).mp hp1
            obtain ⟨i7, hi7, hp1⟩ := (bind_eq_ok _ _ _).mp hp1
            ok_inj hp1; obtain ⟨rfl, -⟩ := hp1
            split at hi7
            · subst bx; have := ne_of_excl_i hx hbx; rw [i64_add1 hi7]; omega
            · ok_inj hi7; subst hi7; exact A1
          · ok_inj hp1; obtain ⟨rfl, -⟩ := hp1; exact A1
        obtain ⟨p2, hp2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨b', mv2⟩ := p2
        have H2 : (ρ n.val).toInt ≤ b'.val := by
          split at hp2
          · obtain ⟨k, hk, hp2⟩ := (bind_eq_ok _ _ _).mp hp2
            simp only [lift] at hk; ok_inj hk; subst hk
            obtain ⟨bx, hbx, hp2⟩ := (bind_eq_ok _ _ _).mp hp2
            split at hp2
            · subst bx
              obtain ⟨i8, hi8, hp2⟩ := (bind_eq_ok _ _ _).mp hp2
              ok_inj hp2; obtain ⟨rfl, -⟩ := hp2
              have := ne_of_excl_i hx hbx; rw [i64_sub1 hi8]; omega
            · ok_inj hp2; obtain ⟨rfl, -⟩ := hp2; exact A2
          · ok_inj hp2; obtain ⟨rfl, -⟩ := hp2; exact A2
        obtain ⟨p3, hp3, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨c', mv3⟩ := p3
        have H3 : c'.val ≤ (ρ n.val).toNat := by
          split at hp3
          · obtain ⟨bx, hbx, hp3⟩ := (bind_eq_ok _ _ _).mp hp3
            split at hp3
            · subst bx
              obtain ⟨i8, hi8, hp3⟩ := (bind_eq_ok _ _ _).mp hp3
              ok_inj hp3; obtain ⟨rfl, -⟩ := hp3
              have := ne_of_excl_u hx hbx; rw [u64_add1 hi8]; omega
            · ok_inj hp3; obtain ⟨rfl, -⟩ := hp3; exact C1
          · ok_inj hp3; obtain ⟨rfl, -⟩ := hp3; exact C1
        obtain ⟨p4, hp4, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨e', mv4⟩ := p4
        have H4 : (ρ n.val).toNat ≤ e'.val := by
          split at hp4
          · obtain ⟨bx, hbx, hp4⟩ := (bind_eq_ok _ _ _).mp hp4
            split at hp4
            · subst bx
              obtain ⟨i9, hi9, hp4⟩ := (bind_eq_ok _ _ _).mp hp4
              ok_inj hp4; obtain ⟨rfl, -⟩ := hp4
              have := ne_of_excl_u hx hbx; rw [u64_sub1 hi9]; omega
            · ok_inj hp4; obtain ⟨rfl, -⟩ := hp4; exact C2
          · ok_inj hp4; obtain ⟨rfl, -⟩ := hp4; exact C2
        obtain ⟨m1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb; subst hb
        exact ⟨H1, H2, H3, H4⟩
      · ok_inj hb
    · ok_inj hb
  · rintro ⟨a, b, c, e, mv, mvd⟩ r inv hb
    unfold certcheck_derive.reduce_loop.body at hb
    dsimp only at hb inv
    split at hb
    · split at hb
      · obtain ⟨p1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨p2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨p3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨p4, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨m1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; exact ⟨rfl, inv⟩
    · ok_inj hb; subst hb; exact ⟨rfl, inv⟩

theorem bv_and_sign (u : U64) : (u &&& 9223372036854775808#u64).bv = u.bv &&& 0x8000000000000000#64 := rfl

theorem u64_ne_zero {u : U64} (h : (u != 0#u64) = true) : u.bv ≠ 0#64 := by
  intro e; have : u = 0#u64 := (UScalar.eq_equiv_bv_eq _ _).mpr (e.trans rfl)
  subst this; simp at h

set_option maxHeartbeats 8000000 in
/-- **`reduce`** keeps `γ` (the excluded points are not the word). -/
theorem reduce_gam {ρ : Nat → BitVec 64} {st : certcheck_derive.St} {n : U32}
    {d0 r : certcheck_derive.Dom} (hx : ExOk ρ st) (h0 : (absD d0).gam (ρ n.val))
    (h : certcheck_derive.reduce st n d0 = ok r) : (absD r).gam (ρ n.val) := by
  generalize hX : ρ n.val = x at h0
  obtain ⟨hK, s1, s2, u1, u2⟩ := h0
  simp only [absD] at hK s1 s2 u1 u2
  have F := KB.ule hK
  have F1 : d0.o.val ≤ x.toNat := by rw [u64_val]; exact BitVec.le_def.mp F.1
  have F2 : x.toNat ≤ (~~~d0.z).val := by
    rw [u64_val]; exact BitVec.le_def.mp F.2
  have tr := toInt_range x
  have nr := toNat_lt x
  unfold certcheck_derive.reduce at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have Hi : i.val ≤ x.toNat := by
    split at hi <;> ok_inj hi <;> subst hi <;> omega
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have Hi2 : x.toNat ≤ i2.val := by
    split at hi2 <;> ok_inj hi2 <;> subst hi2 <;> omega
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi3; ok_inj hi3; subst hi3
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  have Hi4 : i4.val ≤ x.toInt := by
    split at hi4
    · rename_i hz
      have := toInt_nonneg_of_msb (KB.sign_zero hK (by rw [← bv_and_sign]; exact u64_ne_zero hz))
      split at hi4 <;> ok_inj hi4 <;> subst hi4
      · simp; omega
      · exact s1
    · ok_inj hi4; subst hi4; exact s1
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi5; ok_inj hi5; subst hi5
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  have Hi6 : x.toInt ≤ i6.val := by
    split at hi6
    · rename_i ho
      have := toInt_neg_of_msb (KB.sign_one hK (by rw [← bv_and_sign]; exact u64_ne_zero ho))
      split at hi6 <;> ok_inj hi6 <;> subst hi6
      · simp; omega
      · exact s2
    · ok_inj hi6; subst hi6; exact s2
  obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, i8, i9, i10⟩ := q
  try dsimp only at h
  have HB : Bnds x i7 i8 i9 i10 := by
    split at hq
    · rename_i hge
      have h4 : 0 ≤ i4.val := by simpa using hge
      have hXN : x.toInt = (x.toNat : Int) := toInt_eq_toNat_of_nonneg (by omega)
      have c4 := hcastU_val h4
      have c6 := hcastU_val (i := i6) (by omega)
      obtain ⟨k1, hk1, hq⟩ := (bind_eq_ok _ _ _).mp hq; simp only [lift] at hk1; ok_inj hk1; subst hk1
      obtain ⟨i12, hi12, hq⟩ := (bind_eq_ok _ _ _).mp hq
      have Hi12 : i12.val ≤ x.toNat := by
        split at hi12 <;> ok_inj hi12 <;> subst hi12 <;> omega
      obtain ⟨k2, hk2, hq⟩ := (bind_eq_ok _ _ _).mp hq; simp only [lift] at hk2; ok_inj hk2; subst hk2
      obtain ⟨i14, hi14, hq⟩ := (bind_eq_ok _ _ _).mp hq
      have Hi14 : x.toNat ≤ i14.val := by
        split at hi14 <;> ok_inj hi14 <;> subst hi14 <;> omega
      obtain ⟨i15, hi15, hq⟩ := (bind_eq_ok _ _ _).mp hq
      have Hi15 : x.toInt ≤ i15.val := by
        split at hi15
        · rename_i hle
          have hle' : i14.val ≤ 2 ^ 63 - 1 := by simpa using hle
          obtain ⟨k3, hk3, hi15⟩ := (bind_eq_ok _ _ _).mp hi15
          simp only [lift] at hk3; ok_inj hk3; subst hk3
          have c14 := hcastI_val hle'
          split at hi15 <;> ok_inj hi15 <;> subst hi15 <;> omega
        · ok_inj hi15; subst hi15; exact Hi6
      obtain ⟨i16, hi16, hq⟩ := (bind_eq_ok _ _ _).mp hq
      have Hi16 : i16.val ≤ x.toInt := by
        split at hi16
        · rename_i hle
          have hle' : i12.val ≤ 2 ^ 63 - 1 := by simpa using hle
          obtain ⟨k3, hk3, hi16⟩ := (bind_eq_ok _ _ _).mp hi16
          simp only [lift] at hk3; ok_inj hk3; subst hk3
          have c12 := hcastI_val hle'
          split at hi16 <;> ok_inj hi16 <;> subst hi16 <;> omega
        · ok_inj hi16; subst hi16; exact Hi4
      ok_inj hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      exact ⟨Hi16, Hi15, Hi12, Hi14⟩
    · ok_inj hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      exact ⟨Hi4, Hi6, Hi, Hi2⟩
  obtain ⟨lr, hlr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st1, i11, i12, i13, i14⟩ := lr
  try dsimp only at h
  obtain ⟨est, L1, L2, L3, L4⟩ := reduce_loop_ok hx (by rw [hX]; exact HB) hlr
  dsimp only at est L1 L2 L3 L4
  have hx1 : ExOk ρ st1 := by rw [est]; exact hx
  rw [hX] at L1 L2 L3 L4
  obtain ⟨pp, hpp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i15, i16⟩ := pp
  try dsimp only at h
  have HP : i15.val ≤ x.toInt ∧ x.toInt ≤ i16.val := by
    split at hpp
    · rename_i heq
      obtain ⟨k, hk, hpp⟩ := (bind_eq_ok _ _ _).mp hpp
      simp only [lift] at hk; ok_inj hk; subst hk
      obtain ⟨bx, hbx, hpp⟩ := (bind_eq_ok _ _ _).mp hpp
      split at hpp
      · subst bx
        have := ne_of_excl_i hx1 hbx
        rw [hX] at this
        subst heq; omega
      · ok_inj hpp; obtain ⟨rfl, rfl⟩ := hpp; exact ⟨L1, L2⟩
    · ok_inj hpp; obtain ⟨rfl, rfl⟩ := hpp; exact ⟨L1, L2⟩
  try rw [hX]
  replace h : (if i15 = i16 then do
      let b ← certcheck_derive.dom_empty { d0 with slo := i15, shi := i16, ulo := i13, uhi := i14 }
      if b then ok { d0 with slo := i15, shi := i16, ulo := i13, uhi := i14 }
      else do
        let k ← lift (IScalar.hcast .U64 i15)
        let i17 ← lift (d0.o ||| k)
        let i18 ← lift (~~~ k)
        let i19 ← lift (d0.z ||| i18)
        ok ({ z := i19, o := i17, slo := i15, shi := i16, ulo := i13, uhi := i14 } : certcheck_derive.Dom)
    else ok { d0 with slo := i15, shi := i16, ulo := i13, uhi := i14 }) = ok r := h
  split at h
  · rename_i heq
    obtain ⟨bx, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · ok_inj h; subst h; exact ⟨hK, HP.1, HP.2, L3, L4⟩
    · obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hk; ok_inj hk; subst hk
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at ho1; ok_inj ho1; subst ho1
      obtain ⟨z1, hz1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hz1; ok_inj hz1; subst hz1
      obtain ⟨z2, hz2, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hz2; ok_inj hz2; subst hz2
      ok_inj h; subst h
      have ex : x = i15.bv := BitVec.eq_of_toInt_eq (by show x.toInt = (IScalar.bv i15).toInt; have := i64_val i15; subst heq; omega)
      have kx : KB (~~~(IScalar.hcast .U64 i15).bv) (IScalar.hcast .U64 i15).bv x := by
        rw [hcastU_bv, ex]; exact KB.exact _
      exact ⟨KB.meet hK kx, HP.1, HP.2, L3, L4⟩
  · ok_inj h; subst h; exact ⟨hK, HP.1, HP.2, L3, L4⟩

/-! ## `set_dom`, `meet` -/

private theorem vec_index_mut_ok' {α} {v : alloc.vec.Vec α} {i : Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    ∃ hi : i.val < v.val.length, p.1 = v.val[i.val] ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, hxe⟩ := vec_index_ok' hx'
  refine ⟨hi, ?_, fun y => ?_⟩
  · rw [← Result.ok_injective h]; exact hxe
  · rw [← Result.ok_injective h]
    simp

/-- The frame of `set_dom`: everything but `doms` unchanged. -/
def SameBut (st st' : certcheck_derive.St) : Prop :=
  st'.ex = st.ex ∧ st'.rel = st.rel ∧ st'.vals = st.vals ∧ st'.bottom = st.bottom

theorem set_dom_ok {ρ : Nat → BitVec 64} {st st' : certcheck_derive.St} {n : U32}
    {d : certcheck_derive.Dom} (hd : DomsOk ρ st) (hn : (absD d).gam (ρ n.val))
    (h : certcheck_derive.set_dom st n d = ok st') :
    DomsOk ρ st' ∧ SameBut st st' ∧ st'.bad = st.bad := by
  unfold certcheck_derive.set_dom certcheck_derive.set_dom_loop at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, v1, v2, v3, b, b1, found⟩ := r
  have L := BeamcProofs.Opt.Escape.loop_success _
    (fun (s : certcheck_derive.St × Bool × Usize) => DomsOk ρ s.1 ∧ SameBut st s.1 ∧ s.1.bad = st.bad)
    (fun (r : (alloc.vec.Vec (U32 × certcheck_derive.Dom)) × (alloc.vec.Vec (U32 × U64)) ×
        (alloc.vec.Vec (U8 × U32 × U32)) × (alloc.vec.Vec (U32 × Bool)) × Bool × Bool × Bool) =>
      (∀ p ∈ r.1.val, (absD p.2).gam (ρ p.1.val)) ∧ r.2.1 = st.ex ∧ r.2.2.1 = st.rel ∧
        r.2.2.2.1 = st.vals ∧ r.2.2.2.2.1 = st.bottom ∧ r.2.2.2.2.2.1 = st.bad) ?_ ?_ _ _
    ⟨hd, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ hr
  · obtain ⟨Lv, rfl, rfl, rfl, rfl, rfl⟩ := L
    cases found
    · obtain ⟨v4, hv4, h⟩ := (bind_eq_ok _ _ _).mp h
      ok_inj h; subst h
      refine ⟨?_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      intro p hp
      have e := BeamcProofs.Ssa.push_ok _ _ _ hv4
      try simp only at hp
      rw [e] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact Lv p hp
      · simp at hp; subst hp; exact hn
    · replace h : (ok (certcheck_derive.St.mk v st.ex st.rel st.vals st.bottom st.bad) : Result certcheck_derive.St) = ok st' := h
      ok_inj h; subst h; exact ⟨Lv, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨s, f, i⟩ s' ⟨Ld, ⟨e1, e2, e3, e4⟩, e5⟩ hb
    unfold certcheck_derive.set_dom_loop.body at hb
    dsimp only at hb ⊢
    split at hb
    · obtain ⟨p, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i2, d0'⟩ := p
      try dsimp only at hb
      obtain ⟨q, hq, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨v', f'⟩ := q
      try dsimp only at hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb; subst hb
      have Hv : ∀ p ∈ v'.val, (absD p.2).gam (ρ p.1.val) := by
        split at hq
        · rename_i he
          obtain ⟨pm, hpm, hq⟩ := (bind_eq_ok _ _ _).mp hq
          obtain ⟨⟨i4, dd⟩, back⟩ := pm
          replace hq : (ok (back (i4, d), true) : Result _) = ok (v', f') := hq
          ok_inj hq
          obtain ⟨rfl, -⟩ := hq
          obtain ⟨hlt, hp1, hset⟩ := vec_index_mut_ok' hpm
          obtain ⟨_, hpe⟩ := vec_index_ok' hp
          have e44 : i4 = n := by
            have := hp1.trans hpe.symm
            simp only [Prod.mk.injEq] at this
            rw [this.1, he]
          intro p' hp'
          rw [hset] at hp'
          rcases List.mem_or_eq_of_mem_set hp' with hp' | hp'
          · exact Ld p' hp'
          · subst hp'; simp only; rw [e44]; exact hn
        · ok_inj hq; obtain ⟨rfl, -⟩ := hq; exact Ld
      exact ⟨Hv, ⟨e1, e2, e3, e4⟩, e5⟩
    · ok_inj hb
  · rintro ⟨s, f, i⟩ r ⟨Ld, ⟨e1, e2, e3, e4⟩, e5⟩ hb
    unfold certcheck_derive.set_dom_loop.body at hb
    dsimp only at hb ⊢
    split at hb
    · obtain ⟨p, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i2, d0'⟩ := p
      try dsimp only at hb
      obtain ⟨q, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨v', f'⟩ := q
      try dsimp only at hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
    · ok_inj hb; subst hb; exact ⟨Ld, e1, e2, e3, e4, e5⟩

set_option maxHeartbeats 4000000 in
/-- **`meet`** with a domain holding `ρ n`: `DomsOk` kept, nothing else but `doms` / `bad` changes,
and `bottom` is not set (the met domain holds `ρ n`, so it is not empty). -/
theorem meet_ok {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {n : U32} {d : certcheck_derive.Dom}
    (hd : DomsOk ρ st) (hx : ExOk ρ st)
    (himm : ∀ k, ar.nodes.val[n.val]? = some (.Imm k) → ρ n.val = k.bv)
    (hn : (absD d).gam (ρ n.val)) (h : certcheck_derive.meet ar st n d = ok st') :
    DomsOk ρ st' ∧ SameBut st st' := by
  unfold certcheck_derive.meet at h
  split at h
  · ok_inj h; subst h; exact ⟨hd, rfl, rfl, rfl, rfl⟩
  obtain ⟨hb0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  case isFalse => ok_inj h; subst h; exact ⟨hd, rfl, rfl, rfl, rfl⟩
  obtain ⟨old, hold, h⟩ := (bind_eq_ok _ _ _).mp h
  have ho := dom_of_gam hd himm hold
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi; ok_inj hi; subst hi
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [lift] at hi1; ok_inj hi1; subst hi1
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  have hmg : (absD ({ z := (old.z ||| d.z), o := (old.o ||| d.o), slo := i2, shi := i3, ulo := i4, uhi := i5 } : certcheck_derive.Dom)).gam (ρ n.val) := by
    obtain ⟨k1, a1, a2, a3, a4⟩ := ho
    obtain ⟨k2, b1, b2, b3, b4⟩ := hn
    simp only [absD] at *
    refine ⟨KB.meet k1 k2, ?_, ?_, ?_, ?_⟩
    · split at hi2 <;> ok_inj hi2 <;> subst hi2 <;> assumption
    · split at hi3 <;> ok_inj hi3 <;> subst hi3 <;> assumption
    · split at hi4 <;> ok_inj hi4 <;> subst hi4 <;> assumption
    · split at hi5 <;> ok_inj hi5 <;> subst hi5 <;> assumption
  have hmr := reduce_gam hx hmg hm
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hb' := dom_empty_ok hmr hb
  subst hb'
  obtain ⟨st1, hst1, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ↓reduceIte] at hst1
  ok_inj hst1; subst hst1
  obtain ⟨D1, S1, -⟩ := set_dom_ok hd hmr h
  exact ⟨D1, S1⟩

end BeamcProofs.RouteB.Derive
