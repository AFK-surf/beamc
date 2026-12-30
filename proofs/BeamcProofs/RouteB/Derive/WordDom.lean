import BeamcProofs.RouteB.Derive.WordDomBits

/-! # The word domain's concretization `γ` and the soundness of its operations (B3)

`certcheck_derive.rs`'s `Dom` read at the value level: known bits `z`/`o` (`BitVec 64`), the signed
interval `[slo, shi]` (`Int`, the `i64` values) and the unsigned interval `[ulo, uhi]` (`Nat`, the
`u64` values). `D.gam d x` says the word `x` is in `d`. Each step of `reduce` / `meet` /
`constrain` / `exact` / `top` keeps `γ`, and `dom_empty`, `known`, `mask_is`, `mask_not`,
`word_ne` are sound readings. The bridge to the extracted functions (`Std.U64`/`Std.I64` `.val`)
is in `derive_sound`.
-/

namespace BeamcProofs.RouteB.Derive

/-- The value-level `Dom`. -/
structure D where
  z : BitVec 64
  o : BitVec 64
  slo : Int
  shi : Int
  ulo : Nat
  uhi : Nat

/-- `γ`: the word `x` is in the domain. -/
def D.gam (d : D) (x : BitVec 64) : Prop :=
  KB d.z d.o x ∧ d.slo ≤ x.toInt ∧ x.toInt ≤ d.shi ∧ d.ulo ≤ x.toNat ∧ x.toNat ≤ d.uhi

def D.top : D := ⟨0, 0, -2 ^ 63, 2 ^ 63 - 1, 0, 2 ^ 64 - 1⟩

def D.exact (k : BitVec 64) : D := ⟨~~~k, k, k.toInt, k.toInt, k.toNat, k.toNat⟩

theorem toNat_lt (x : BitVec 64) : x.toNat < 2 ^ 64 := x.isLt

theorem D.top_gam (x : BitVec 64) : D.top.gam x := by
  have := toInt_range x; have := toNat_lt x
  exact ⟨KB.top x, by simp [D.top]; omega, by simp [D.top]; omega, by simp [D.top],
    by simp [D.top]; omega⟩

theorem D.exact_gam (k : BitVec 64) : (D.exact k).gam k :=
  ⟨KB.exact k, Int.le_refl _, Int.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- In `exact k`, only `k`. -/
theorem D.exact_only {k x : BitVec 64} (h : (D.exact k).gam x) : x = k := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h; simp only [D.exact] at h1 h2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a := bit h1 i; have b := bit h2 i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at a b
  bcases [x.getLsbD i, k.getLsbD i]

/-! ## `meet` -/

def D.meet (a b : D) : D :=
  ⟨a.z ||| b.z, a.o ||| b.o, max a.slo b.slo, min a.shi b.shi, max a.ulo b.ulo, min a.uhi b.uhi⟩

theorem D.meet_gam {a b : D} {x : BitVec 64} (ha : a.gam x) (hb : b.gam x) : (a.meet b).gam x := by
  obtain ⟨k1, a1, a2, a3, a4⟩ := ha; obtain ⟨k2, b1, b2, b3, b4⟩ := hb
  exact ⟨KB.meet k1 k2, by simp [D.meet]; omega, by simp [D.meet]; omega,
    by simp [D.meet]; omega, by simp [D.meet]; omega⟩

/-- `dom_empty`: a domain with a known-zero-and-one bit or a crossed interval holds no word. -/
theorem D.empty_not_gam {d : D} {x : BitVec 64} (h : d.z &&& d.o ≠ 0 ∨ d.shi < d.slo ∨ d.uhi < d.ulo)
    (hx : d.gam x) : False := by
  obtain ⟨k, a1, a2, a3, a4⟩ := hx
  rcases h with h | h | h
  · exact h (KB.disjoint k)
  · omega
  · omega

/-! ## `reduce`, step by step -/

/-- Known bits bound the unsigned interval: `o ≤ x ≤ ~~~z`. -/
theorem D.reduce_kb {d : D} {x : BitVec 64} (h : d.gam x) :
    d.o.toNat ≤ x.toNat ∧ x.toNat ≤ (~~~d.z).toNat := by
  have := KB.ule h.1
  exact ⟨BitVec.le_def.mp this.1, BitVec.le_def.mp this.2⟩

theorem D.reduce1_gam {d : D} {x : BitVec 64} (h : d.gam x) :
    ({ d with ulo := max d.ulo d.o.toNat, uhi := min d.uhi (~~~d.z).toNat } : D).gam x := by
  have := D.reduce_kb h
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  exact ⟨k, a1, a2, Nat.max_le.mpr ⟨a3, this.1⟩, Nat.le_min.mpr ⟨a4, this.2⟩⟩

theorem toInt_nonneg_of_msb {x : BitVec 64} (h : x.msb = false) : 0 ≤ x.toInt := by
  rw [BitVec.toInt_eq_msb_cond, h]; simp

theorem toInt_neg_of_msb {x : BitVec 64} (h : x.msb = true) : x.toInt ≤ -1 := by
  have := BitVec.toInt_neg_of_msb_true h; omega

/-- The sign bit known zero: `slo ≥ 0`. -/
theorem D.reduce_sign0 {d : D} {x : BitVec 64} (h : d.gam x)
    (hs : d.z &&& 0x8000000000000000#64 ≠ 0) : ({ d with slo := max d.slo 0 } : D).gam x := by
  have := toInt_nonneg_of_msb (KB.sign_zero h.1 hs)
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  exact ⟨k, by simp; omega, a2, a3, a4⟩

/-- The sign bit known one: `shi ≤ -1`. -/
theorem D.reduce_sign1 {d : D} {x : BitVec 64} (h : d.gam x)
    (hs : d.o &&& 0x8000000000000000#64 ≠ 0) : ({ d with shi := min d.shi (-1) } : D).gam x := by
  have := toInt_neg_of_msb (KB.sign_one h.1 hs)
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  exact ⟨k, a1, by simp; omega, a3, a4⟩

/-- On the non-negative half, `toInt` and `toNat` agree. -/
theorem toInt_eq_toNat_of_nonneg {x : BitVec 64} (h : 0 ≤ x.toInt) : x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split <;> rename_i c
  · rfl
  · have := toNat_lt x; omega

/-- Both intervals on the non-negative half: each bounds the other (`reduce`'s third block). -/
theorem D.reduce_agree {d : D} {x : BitVec 64} (h : d.gam x) (hs : 0 ≤ d.slo) :
    ({ d with ulo := max d.ulo d.slo.toNat, uhi := min d.uhi d.shi.toNat,
              shi := if d.uhi ≤ 2 ^ 63 - 1 then min d.shi d.uhi else d.shi,
              slo := if d.ulo ≤ 2 ^ 63 - 1 then max d.slo d.ulo else d.slo } : D).gam x := by
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  have e := toInt_eq_toNat_of_nonneg (by omega : 0 ≤ x.toInt)
  refine ⟨k, ?_, ?_, ?_, ?_⟩ <;> simp only
  · split <;> omega
  · split <;> omega
  · omega
  · omega

/-- An excluded point at the signed low end moves it up. -/
theorem D.reduce_ex_slo {d : D} {x : BitVec 64} (h : d.gam x) (hx : x ≠ BitVec.ofInt 64 d.slo) :
    ({ d with slo := d.slo + 1 } : D).gam x := by
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  refine ⟨k, ?_, a2, a3, a4⟩
  simp only
  rcases Int.lt_or_eq_of_le a1 with c | c
  · omega
  · exact (hx (by rw [c, BitVec.ofInt_toInt])).elim

theorem D.reduce_ex_shi {d : D} {x : BitVec 64} (h : d.gam x) (hx : x ≠ BitVec.ofInt 64 d.shi) :
    ({ d with shi := d.shi - 1 } : D).gam x := by
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  refine ⟨k, a1, ?_, a3, a4⟩
  simp only
  rcases Int.lt_or_eq_of_le a2 with c | c
  · omega
  · exact (hx (by rw [← c, BitVec.ofInt_toInt])).elim

theorem D.reduce_ex_ulo {d : D} {x : BitVec 64} (h : d.gam x) (hx : x ≠ BitVec.ofNat 64 d.ulo) :
    ({ d with ulo := d.ulo + 1 } : D).gam x := by
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  refine ⟨k, a1, a2, ?_, a4⟩
  simp only
  rcases Nat.lt_or_eq_of_le a3 with c | c
  · omega
  · exact (hx (by rw [c, BitVec.ofNat_toNat, BitVec.setWidth_eq])).elim

theorem D.reduce_ex_uhi {d : D} {x : BitVec 64} (h : d.gam x) (hx : x ≠ BitVec.ofNat 64 d.uhi) :
    ({ d with uhi := d.uhi - 1 } : D).gam x := by
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  refine ⟨k, a1, a2, a3, ?_⟩
  simp only
  rcases Nat.lt_or_eq_of_le a4 with c | c
  · omega
  · exact (hx (by rw [← c, BitVec.ofNat_toNat, BitVec.setWidth_eq])).elim

/-- A single signed point: it is the word, every bit known (`reduce`'s last block). -/
theorem D.reduce_point {d : D} {x : BitVec 64} (h : d.gam x) (hp : d.slo = d.shi) :
    x = BitVec.ofInt 64 d.slo ∧
      ({ d with o := d.o ||| BitVec.ofInt 64 d.slo, z := d.z ||| ~~~(BitVec.ofInt 64 d.slo) } : D).gam x := by
  obtain ⟨k, a1, a2, a3, a4⟩ := h
  have ex : x = BitVec.ofInt 64 d.slo := by
    rw [show d.slo = x.toInt by omega, BitVec.ofInt_toInt]
  refine ⟨ex, ?_, a1, a2, a3, a4⟩
  have kx : KB (~~~(BitVec.ofInt 64 d.slo)) (BitVec.ofInt 64 d.slo) x := by
    rw [ex]; exact KB.exact _
  exact KB.meet k kx

/-! ## Readings -/

theorem D.known_sound {d : D} {x : BitVec 64} (h : d.gam x) (hk : d.z ||| d.o = ~~~0#64) :
    x = d.o := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a := bit h1 i; have b := bit h2 i; have c := bit hk i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not] at a b c
  bcases [x.getLsbD i, d.z.getLsbD i, d.o.getLsbD i]

theorem D.mask_is_sound {d : D} {x m v : BitVec 64} (h : d.gam x)
    (h1 : (d.z ||| d.o) &&& m = m) (h2 : d.o &&& m = v &&& m) : x &&& m = v &&& m := by
  obtain ⟨⟨k1, k2⟩, -⟩ := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have a := bit k1 i; have b := bit k2 i; have c := bit h1 i; have e := bit h2 i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at a b c e ⊢
  bcases [x.getLsbD i, d.z.getLsbD i, d.o.getLsbD i, m.getLsbD i, v.getLsbD i]

theorem D.mask_not_sound {d : D} {x m v : BitVec 64} (h : d.gam x)
    (hn : d.o &&& m &&& ~~~v ≠ 0 ∨ d.z &&& m &&& v ≠ 0) : x &&& m ≠ v &&& m := by
  obtain ⟨⟨k1, k2⟩, -⟩ := h
  intro he
  rcases hn with hn | hn <;>
  · apply hn; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have a := bit k1 i; have b := bit k2 i; have c := bit he i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at a b c ⊢
    bcases [x.getLsbD i, d.z.getLsbD i, d.o.getLsbD i, m.getLsbD i, v.getLsbD i]

/-- `word_ne`: `x ≠ k` (the excluded-point disjunct is the caller's). -/
theorem D.word_ne_sound {d : D} {x k : BitVec 64} (h : d.gam x)
    (hn : d.o &&& ~~~k ≠ 0 ∨ d.z &&& k ≠ 0 ∨ k.toInt < d.slo ∨ d.shi < k.toInt ∨
      k.toNat < d.ulo ∨ d.uhi < k.toNat) : x ≠ k := by
  rintro rfl
  obtain ⟨⟨k1, k2⟩, a1, a2, a3, a4⟩ := h
  rcases hn with hn | hn | hn | hn | hn | hn
  · exact hn (KB.not_one ⟨k1, k2⟩)
  · exact hn (KB.zero_and ⟨k1, k2⟩)
  all_goals omega

/-! ## `constrain` (the domain it meets; `C_NE` adds an excluded point instead) -/

theorem D.constrain_slt {x k : BitVec 64} (h : x.slt k) :
    ({ D.top with shi := k.toInt - 1 } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, a1, -, a3, a4⟩ := this
  exact ⟨t, a1, by simp only; rw [BitVec.slt_iff_toInt_lt] at h; omega, a3, a4⟩

theorem D.constrain_sle {x k : BitVec 64} (h : x.sle k) : ({ D.top with shi := k.toInt } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, a1, -, a3, a4⟩ := this
  exact ⟨t, a1, by simp only; rw [BitVec.sle_iff_toInt_le] at h; omega, a3, a4⟩

theorem D.constrain_sgt {x k : BitVec 64} (h : k.slt x) :
    ({ D.top with slo := k.toInt + 1 } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, -, a2, a3, a4⟩ := this
  exact ⟨t, by simp only; rw [BitVec.slt_iff_toInt_lt] at h; omega, a2, a3, a4⟩

theorem D.constrain_sge {x k : BitVec 64} (h : k.sle x) : ({ D.top with slo := k.toInt } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, -, a2, a3, a4⟩ := this
  exact ⟨t, by simp only; rw [BitVec.sle_iff_toInt_le] at h; omega, a2, a3, a4⟩

theorem D.constrain_ult {x k : BitVec 64} (h : x < k) :
    ({ D.top with uhi := k.toNat - 1 } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, a1, a2, a3, -⟩ := this
  exact ⟨t, a1, a2, a3, by simp only; rw [BitVec.lt_def] at h; omega⟩

theorem D.constrain_ule {x k : BitVec 64} (h : x ≤ k) : ({ D.top with uhi := k.toNat } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, a1, a2, a3, -⟩ := this
  exact ⟨t, a1, a2, a3, by simp only; rw [BitVec.le_def] at h; omega⟩

theorem D.constrain_ugt {x k : BitVec 64} (h : k < x) :
    ({ D.top with ulo := k.toNat + 1 } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, a1, a2, -, a4⟩ := this
  exact ⟨t, a1, a2, by simp only; rw [BitVec.lt_def] at h; omega, a4⟩

theorem D.constrain_uge {x k : BitVec 64} (h : k ≤ x) : ({ D.top with ulo := k.toNat } : D).gam x := by
  have := D.top_gam x; obtain ⟨t, a1, a2, -, a4⟩ := this
  exact ⟨t, a1, a2, by simp only; rw [BitVec.le_def] at h; omega, a4⟩

/-- The `bottom` cases of `constrain`: `x < MIN`, `x > MAX`, `x <u 0`, `x >u MAX` are false. -/
theorem constrain_bottom (x : BitVec 64) :
    ¬ x.slt (BitVec.intMin 64) ∧ ¬ (BitVec.intMax 64).slt x ∧ ¬ x < 0#64 ∧ ¬ (~~~0#64) < x := by
  have r := toInt_range x
  have emin : (BitVec.intMin 64).toInt = -2 ^ 63 := by decide
  have emax : (BitVec.intMax 64).toInt = 2 ^ 63 - 1 := by decide
  have eall : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.slt_iff_toInt_lt, emin]; omega
  · rw [BitVec.slt_iff_toInt_lt, emax]; omega
  · rw [BitVec.lt_def]; simp
  · rw [BitVec.lt_def, eall]; have := x.isLt; omega

end BeamcProofs.RouteB.Derive
