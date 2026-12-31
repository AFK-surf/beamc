import BeamcProofs.Top.NativeFinishExports
import BeamcProofs.EncodeVerifyLits
import BeamcProofs.Sim.MachToIsa.VerifyEnvPrim
import BeamcProofs.EncodeVerifyLitsCertified

/-!
# The literal areas survive `link_reflection` (`litSees_of_run`, gap 2)

`finish_checked` validates the encoding `out` (`verify_encoded_layout_certified`, which runs
`lits::check`) and then links the reflection table into `.rodata` (`link_reflection`): it rewrites
the export header's `extra` word `[off + 4, off + 8)` and appends behind the old end. The final
image is `out` with that `.rodata` (and the validator's tables and the reflection atoms). The
literal check (`export_header_before`) puts the export header before `beamc_pure_literals`, and
the literal areas are decoded only from bytes at or after it, which the link keeps: so the final
image decodes to the same literal areas (`decode_areas_final`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.LitSnap

open BeamcCore.Verify BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)

/-! ## Byte arrays that agree from `base` on -/

/-- `b2` keeps every byte of `b` at or after `base` (and is at least as long). -/
def Agree (b b2 : Slice Std.U8) (base : Nat) : Prop :=
  b.val.length ≤ b2.val.length ∧ ∀ i, base ≤ i → i < b.val.length → b2.val[i]? = b.val[i]?

private theorem uadd {x y z : Std.Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

theorem sidx_congr {b b2 : Slice Std.U8} {q : Std.Usize} {x : Std.U8}
    (h : Slice.index_usize b q = ok x) (e : b2.val[q.val]? = b.val[q.val]?) :
    Slice.index_usize b2 q = ok x := by
  obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ h
  have e2 : b2.val[q.val]? = some b.val[q.val] := by rw [e, List.getElem?_eq_getElem hi]
  rw [Slice.index_usize]
  split
  · rename_i hn; simp [e2] at hn
  · rename_i y hy; simp [e2] at hy; rw [hy]

theorem rd32_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base) {p : Std.Usize}
    {v : Std.U32} (hp : base ≤ p.val) (h : encode.verify.rd32 b p = ok (some v)) :
    encode.verify.rd32 b2 p = ok (some v) := by
  have h0 := h
  unfold encode.verify.rd32 at h0
  obtain ⟨i, hi, h0⟩ := (bind_eq_ok _ _ _).mp h0
  have vi := uadd hi
  dsimp only at h0
  split at h0
  swap
  · simp at h0
  rename_i hle
  have hle' : p.val + 4 ≤ b.val.length := by
    have : i.val ≤ (Slice.len b).val := hle
    simp at this vi; omega
  obtain ⟨a, ha, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨i3, hi3, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨c, hc, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨i5, hi5, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨d, hd, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨i7, hi7, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨e, he, h0⟩ := (bind_eq_ok _ _ _).mp h0
  have v3 := uadd hi3; have v5 := uadd hi5; have v7 := uadd hi7
  simp at v3 v5 v7
  unfold encode.verify.rd32
  rw [hi, bind_ok]
  have g2 : i ≤ Slice.len b2 := by
    have hv : i.val = p.val + 4 := by simpa using vi
    have l2 : (Slice.len b2).val = b2.val.length := by simp
    have := A.1
    show i.val ≤ (Slice.len b2).val
    rw [l2]; omega
  dsimp only
  rw [if_pos g2]
  rw [sidx_congr ha (A.2 _ hp (by omega)), bind_ok, hi3, bind_ok,
    sidx_congr hc (A.2 _ (by omega) (by omega)), bind_ok, hi5, bind_ok,
    sidx_congr hd (A.2 _ (by omega) (by omega)), bind_ok, hi7, bind_ok,
    sidx_congr he (A.2 _ (by omega) (by omega)), bind_ok]
  exact h0

theorem rd64_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base) {p : Std.Usize}
    {v : Std.U64} (hp : base ≤ p.val) (h : encode.verify.lits.rd64 b p = ok (some v)) :
    encode.verify.lits.rd64 b2 p = ok (some v) := by
  have h0 := h
  unfold encode.verify.lits.rd64 at h0
  obtain ⟨o, ho, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨i, hi, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨o1, ho1, h0⟩ := (bind_eq_ok _ _ _).mp h0
  have vi := uadd hi
  cases o with
  | none => simp at h0
  | some lo =>
  cases o1 with
  | none => simp at h0
  | some hi' =>
  unfold encode.verify.lits.rd64
  rw [rd32_congr A hp ho, bind_ok, hi, bind_ok, rd32_congr A (by simp at vi; omega) ho1, bind_ok]
  exact h0

/-! ## Loops that agree on every step their successful run takes -/

/-- Two loops whose bodies agree on every step of the first loop's run, except a step after which
that run cannot reach `Q`, end alike when the first ends in `Q`. -/
theorem loop_congr {α β} {f g : α → Result (ControlFlow α β)} (P : α → Prop) (Q : β → Prop)
    (μ : α → Nat)
    (hstep : ∀ x, P x → ∀ r, f x = ok r →
      (g x = ok r ∨ ∃ x', r = cont x' ∧ ∀ y, loop f x' = ok y → ¬ Q y) ∧
      (∀ x', r = cont x' → P x' ∧ μ x' < μ x)) :
    ∀ x y, P x → loop f x = ok y → Q y → loop g x = ok y := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hl hq
    rw [loop.eq_1] at hl ⊢
    rw [bind_eq_ok] at hl
    obtain ⟨r, hr, hl⟩ := hl
    obtain ⟨hg, hnext⟩ := hstep x hx r hr
    cases r with
    | done z =>
      simp at hl; subst hl
      rcases hg with hg | ⟨x', hx', -⟩
      · rw [hg, bind_ok]
      · cases hx'
    | cont x' =>
      simp only at hl
      rcases hg with hg | ⟨x'', hx'', doom⟩
      · obtain ⟨hp, hμ⟩ := hnext x' rfl
        rw [hg, bind_ok]
        exact ih (μ x') (h ▸ hμ) x' rfl y hp hl hq
      · cases hx''
        exact absurd hq (doom y hl)

/-! ## `ro_words` -/

/-- `ro_words`' loop with its flag cleared ends with the flag cleared. -/
private theorem ro_loop_false {b : Slice Std.U8} {base len : Std.Usize} {ro : alloc.vec.Vec Std.U64}
    {k : Std.Usize} {y : alloc.vec.Vec Std.U64 × Bool}
    (h : encode.verify.lits.ro_words_loop b base len ro false k = ok y) : y.2 = false := by
  unfold encode.verify.lits.ro_words_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at hr
  unfold encode.verify.lits.ro_words_loop.body at hr
  obtain ⟨i, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
  split at hr
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr
    cases Result.ok_injective hr
    simp only at h; cases Result.ok_injective h; rfl
  · cases Result.ok_injective hr
    simp only at h; cases Result.ok_injective h; rfl

theorem ro_loop_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base) {rb len : Std.Usize}
    (hb : base ≤ rb.val) {ro0 : alloc.vec.Vec Std.U64} {o : Bool} {k : Std.Usize}
    {y : alloc.vec.Vec Std.U64 × Bool}
    (h : encode.verify.lits.ro_words_loop b rb len ro0 o k = ok y) (hy : y.2 = true) :
    encode.verify.lits.ro_words_loop b2 rb len ro0 o k = ok y := by
  unfold encode.verify.lits.ro_words_loop at h ⊢
  refine loop_congr (fun _ => True) (fun y : alloc.vec.Vec Std.U64 × Bool => y.2 = true)
    (fun x : alloc.vec.Vec Std.U64 × Bool × Std.Usize => len.val + 8 - x.2.2.val) ?_ _ _ trivial h hy
  rintro ⟨r0, o, k⟩ - r hr
  try dsimp only at hr ⊢
  unfold encode.verify.lits.ro_words_loop.body at hr ⊢
  obtain ⟨k8, hk8, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have vk8 := uadd hk8
  rw [hk8, bind_ok]
  split at hr
  · rename_i hle8
    have hle8' : k.val + 8 ≤ len.val := by
      have : k8.val ≤ len.val := hle8; simp at vk8; omega
    rw [if_pos hle8]
    cases o with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
      cases Result.ok_injective hr
      exact ⟨Or.inl rfl, fun x' hx' => by cases hx'⟩
    | true =>
      simp only [↓reduceIte] at hr ⊢
      obtain ⟨ik, hik, hr⟩ := (bind_eq_ok _ _ _).mp hr
      have vik := uadd hik
      obtain ⟨ov, hov, hr⟩ := (bind_eq_ok _ _ _).mp hr
      rw [hik, bind_ok]
      cases ov with
      | none =>
        simp only [bind_ok] at hr
        cases Result.ok_injective hr
        refine ⟨Or.inr ⟨_, rfl, fun y hy hq => ?_⟩, fun x' hx' => ?_⟩
        · have := ro_loop_false (by unfold encode.verify.lits.ro_words_loop; exact hy)
          rw [hq] at this; cases this
        · cases hx'; exact ⟨trivial, by simp at vk8 ⊢; omega⟩
      | some w =>
        rw [rd64_congr A (by omega) hov, bind_ok]
        simp only [bind_ok] at hr ⊢
        obtain ⟨ro2, hro2, hr⟩ := (bind_eq_ok _ _ _).mp hr
        rw [hro2, bind_ok]
        cases Result.ok_injective hr
        exact ⟨Or.inl rfl, fun x' hx' => by cases hx'; exact ⟨trivial, by simp at vk8 ⊢; omega⟩⟩
  · rename_i hgt
    rw [if_neg hgt]
    cases Result.ok_injective hr
    exact ⟨Or.inl rfl, fun x' hx' => by cases hx'⟩

theorem ro_words_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base) {rb len : Std.Usize}
    (hb : base ≤ rb.val) {ro : alloc.vec.Vec Std.U64}
    (h : encode.verify.lits.ro_words b rb len = ok (.Ok ro)) :
    encode.verify.lits.ro_words b2 rb len = ok (.Ok ro) := by
  have h0 := h
  unfold encode.verify.lits.ro_words at h0
  obtain ⟨i, hi, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨i1, hi1, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨⟨ro1, ok1⟩, hl, h0⟩ := (bind_eq_ok _ _ _).mp h0
  change (if ok1 = true then _ else _) = _ at h0
  split at h0
  swap
  · obtain ⟨_, -, h0⟩ := (bind_eq_ok _ _ _).mp h0
    cases Result.ok_injective h0
  rename_i hc
  cases Result.ok_injective h0
  subst hc
  have hin : i1 ≤ Slice.len b := by
    by_contra hc
    have e : (decide (i1 ≤ Slice.len b)) = false := by simpa using hc
    rw [e] at hl
    have := ro_loop_false hl
    simp at this
  have hin2 : i1 ≤ Slice.len b2 := by
    have l1 : (Slice.len b).val = b.val.length := by simp
    have l2 : (Slice.len b2).val = b2.val.length := by simp
    have : i1.val ≤ (Slice.len b).val := hin
    have := A.1
    show i1.val ≤ (Slice.len b2).val
    omega
  have e1 : decide (i1 ≤ Slice.len b2) = true := by simpa using hin2
  have e2 : decide (i1 ≤ Slice.len b) = true := by simpa using hin
  rw [e2] at hl
  unfold encode.verify.lits.ro_words
  rw [hi, bind_ok, hi1, bind_ok]
  simp only [e1]
  rw [ro_loop_congr A hb hl rfl, bind_ok]
  rfl

/-! ## `unpack` -/

/-- `unpack`'s loop with `bad` set ends with `bad` set. -/
private theorem unpack_loop_bad {b : Slice Std.U8} {words : Std.Usize}
    {o : alloc.vec.Vec encode.verify.lits.Word} {p : Std.Usize} {bm : Std.U64} {w : Std.Usize}
    {y : alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Std.U64 × Bool}
    (h : encode.verify.lits.unpack_loop b words o p bm w true = ok y) : y.2.2.2 = true := by
  unfold encode.verify.lits.unpack_loop at h
  rw [loop.eq_1] at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at hr
  unfold encode.verify.lits.unpack_loop.body at hr
  split at hr
  · rw [if_pos rfl] at hr
    cases Result.ok_injective hr
    simp only at h; cases Result.ok_injective h; rfl
  · cases Result.ok_injective hr
    simp only at h; cases Result.ok_injective h; rfl

/-- The bitmap stage of `unpack`'s loop body, over a word reader. -/
def S1 (r64 : Std.Usize → Result (Option Std.U64)) (p : Std.Usize) (bitmap : Std.U64) (bad : Bool)
    (i : Std.Usize) : Result (Std.Usize × Std.U64 × Bool) :=
  if i = 0#usize then do
    let o ← r64 p
    let s ← match o with
      | none => ok (bitmap, true)
      | some v => ok (v, bad)
    let p2 ← p + 8#usize
    ok (p2, s.1, s.2)
  else ok (p, bitmap, bad)

/-- The word stage of `unpack`'s loop body, over the readers. -/
def S2 (r32 : Std.Usize → Result (Option Std.U32)) (r64 : Std.Usize → Result (Option Std.U64))
    (out : alloc.vec.Vec encode.verify.lits.Word) (p1 : Std.Usize) (bitmap1 : Std.U64) (bad1 : Bool)
    (i : Std.Usize) : Result (alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Bool) :=
  if bad1 = true then ok (out, p1, bad1)
  else do
    let i1 ← bitmap1 >>> i
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64 then do
      let o ← r32 p1
      let s ← match o with
        | none => ok (out, true)
        | some v => do
          let i3 ← lift (v &&& abi_names.tables.PACKED_LITERAL_READONLY)
          let i4 ← lift (~~~ abi_names.tables.PACKED_LITERAL_READONLY)
          let i5 ← lift (v &&& i4)
          let out3 ← alloc.vec.Vec.push out (encode.verify.lits.Word.Ref
            { readonly := (i3 != 0#u32), offset := i5 })
          ok (out3, bad1)
      let p3 ← p1 + 4#usize
      ok (s.1, p3, s.2)
    else do
      let o ← r64 p1
      let s ← match o with
        | none => ok (out, true)
        | some v => do
          let out3 ← alloc.vec.Vec.push out (encode.verify.lits.Word.Imm v)
          ok (out3, bad1)
      let p3 ← p1 + 8#usize
      ok (s.1, p3, s.2)

theorem body_eq (b : Slice Std.U8) (words : Std.Usize) (out : alloc.vec.Vec encode.verify.lits.Word)
    (p : Std.Usize) (bitmap : Std.U64) (w : Std.Usize) (bad : Bool) :
    encode.verify.lits.unpack_loop.body b words out p bitmap w bad =
      if w < words then
        if bad = true then ok (done (out, p, bitmap, bad))
        else do
          let i ← w % 64#usize
          let s1 ← S1 (encode.verify.lits.rd64 b) p bitmap bad i
          let s2 ← S2 (encode.verify.rd32 b) (encode.verify.lits.rd64 b) out s1.1 s1.2.1 s1.2.2 i
          let w1 ← w + 1#usize
          ok (cont (s2.1, s2.2.1, s1.2.1, w1, s2.2.2))
      else ok (done (out, p, bitmap, bad)) := by
  unfold encode.verify.lits.unpack_loop.body S1 S2
  rfl

theorem S1_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base) {p : Std.Usize}
    (hp : base ≤ p.val) {bm : Std.U64} {i p1 : Std.Usize} {bm1 : Std.U64}
    (h : S1 (encode.verify.lits.rd64 b) p bm false i = ok (p1, bm1, false)) :
    S1 (encode.verify.lits.rd64 b2) p bm false i = ok (p1, bm1, false) ∧ p.val ≤ p1.val := by
  unfold S1 at h ⊢
  split at h
  · rename_i hi0
    rw [if_pos hi0]
    obtain ⟨ov, hov, h'⟩ := (bind_eq_ok _ _ _).mp h
    cases ov with
    | none =>
      simp only [bind_ok] at h'
      obtain ⟨_, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
      cases Result.ok_injective h'
    | some v =>
      simp only [bind_ok] at h'
      obtain ⟨q, hq, h'⟩ := (bind_eq_ok _ _ _).mp h'
      cases Result.ok_injective h'
      refine ⟨by rw [rd64_congr A hp hov, bind_ok]; simp only [bind_ok]; rw [hq, bind_ok], ?_⟩
      have := uadd hq; simp at this; omega
  · rename_i hi0
    rw [if_neg hi0]
    cases Result.ok_injective h
    exact ⟨rfl, le_refl _⟩

theorem S2_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base)
    {o : alloc.vec.Vec encode.verify.lits.Word} {p1 : Std.Usize} (hp : base ≤ p1.val) {bm : Std.U64}
    {i : Std.Usize} {o2 : alloc.vec.Vec encode.verify.lits.Word} {p2 : Std.Usize}
    (h : S2 (encode.verify.rd32 b) (encode.verify.lits.rd64 b) o p1 bm false i = ok (o2, p2, false)) :
    S2 (encode.verify.rd32 b2) (encode.verify.lits.rd64 b2) o p1 bm false i = ok (o2, p2, false) ∧
      p1.val ≤ p2.val := by
  unfold S2 at h ⊢
  rw [if_neg (by simp)] at h ⊢
  obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨j2, hj2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hj1, bind_ok, hj2, bind_ok]
  split at h
  · rename_i hj
    rw [if_pos hj]
    obtain ⟨ov, hov, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ov with
    | none =>
      simp only [bind_ok] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | some v =>
      rw [rd32_congr A hp hov, bind_ok]
      obtain ⟨⟨so, sb⟩, hsv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
      refine ⟨by rw [hsv, bind_ok, hq, bind_ok], ?_⟩
      have := uadd hq; simp at this; omega
  · rename_i hj
    rw [if_neg hj]
    obtain ⟨ov, hov, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ov with
    | none =>
      simp only [bind_ok] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | some v =>
      rw [rd64_congr A hp hov, bind_ok]
      obtain ⟨⟨so, sb⟩, hsv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
      refine ⟨by rw [hsv, bind_ok, hq, bind_ok], ?_⟩
      have := uadd hq; simp at this; omega

/-- `S2` with `bad1` set keeps it. -/
private theorem S2_bad {r32 r64} {o p1 bm i} {y : alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Bool}
    (h : S2 r32 r64 o p1 bm true i = ok y) : y.2.2 = true := by
  unfold S2 at h
  rw [if_pos rfl] at h
  cases Result.ok_injective h; rfl

theorem unpack_loop_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base) {words : Std.Usize}
    {o : alloc.vec.Vec encode.verify.lits.Word} {p : Std.Usize} {bm : Std.U64} {w : Std.Usize}
    {bad : Bool} {y : alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Std.U64 × Bool}
    (hp : base ≤ p.val)
    (h : encode.verify.lits.unpack_loop b words o p bm w bad = ok y) (hy : y.2.2.2 = false) :
    encode.verify.lits.unpack_loop b2 words o p bm w bad = ok y := by
  unfold encode.verify.lits.unpack_loop at h ⊢
  refine loop_congr
    (fun x : alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Std.U64 × Std.Usize × Bool =>
      base ≤ x.2.1.val)
    (fun y : alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Std.U64 × Bool => y.2.2.2 = false)
    (fun x => words.val - x.2.2.2.1.val) ?_ _ _ hp h hy
  rintro ⟨o0, p0, bm0, w0, bad0⟩ hp0 r hr
  try dsimp only at hp0 hr ⊢
  have hp0' : base ≤ p0.val := hp0
  rw [body_eq] at hr ⊢
  split at hr
  swap
  · rename_i hge
    rw [if_neg hge]
    cases Result.ok_injective hr
    exact ⟨Or.inl rfl, fun x' hx' => by cases hx'⟩
  rename_i hlt
  rw [if_pos hlt]
  split at hr
  · rename_i hbad
    rw [if_pos hbad]
    cases Result.ok_injective hr
    exact ⟨Or.inl rfl, fun x' hx' => by cases hx'⟩
  rename_i hbad
  rw [if_neg hbad]
  have hb0 : bad0 = false := by simpa using hbad
  subst hb0
  obtain ⟨i, hi, hr⟩ := (bind_eq_ok _ _ _).mp hr
  obtain ⟨⟨p1, bm1, bad1⟩, h1, hr⟩ := (bind_eq_ok _ _ _).mp hr
  obtain ⟨⟨o1, p2, bad2⟩, h2, hr⟩ := (bind_eq_ok _ _ _).mp hr
  obtain ⟨w1, hw1, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have vw1 := uadd hw1
  cases Result.ok_injective hr
  have hlt' : w0.val < words.val := hlt
  -- a set `bad` dooms the run
  by_cases hb2 : bad2 = true
  · subst hb2
    refine ⟨Or.inr ⟨_, rfl, fun y hy hq => ?_⟩, fun x' hx' => ?_⟩
    · have := unpack_loop_bad (by unfold encode.verify.lits.unpack_loop; exact hy)
      rw [hq] at this; cases this
    · cases hx'
      refine ⟨?_, by simp at vw1 ⊢; omega⟩
      -- `p` only grows
      have g1 : p0.val ≤ p1.val := by
        unfold S1 at h1
        split at h1
        · obtain ⟨_, -, h1⟩ := (bind_eq_ok _ _ _).mp h1
          obtain ⟨⟨_, _⟩, -, h1⟩ := (bind_eq_ok _ _ _).mp h1
          obtain ⟨q, hq, h1⟩ := (bind_eq_ok _ _ _).mp h1
          cases Result.ok_injective h1
          have := uadd hq; simp at this; omega
        · cases Result.ok_injective h1; exact le_refl _
      have g2 : p1.val ≤ p2.val := by
        unfold S2 at h2
        split at h2
        · cases Result.ok_injective h2; exact le_refl _
        · obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
          obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
          split at h2
          · obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
            obtain ⟨⟨_, _⟩, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
            obtain ⟨q, hq, h2⟩ := (bind_eq_ok _ _ _).mp h2
            cases Result.ok_injective h2
            have := uadd hq; simp at this; omega
          · obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
            obtain ⟨⟨_, _⟩, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
            obtain ⟨q, hq, h2⟩ := (bind_eq_ok _ _ _).mp h2
            cases Result.ok_injective h2
            have := uadd hq; simp at this; omega
      exact le_trans (le_trans hp0' g1) g2
  have hb2' : bad2 = false := by simpa using hb2
  subst hb2'
  have hb1 : bad1 = false := by
    cases bad1 with
    | false => rfl
    | true => have := S2_bad h2; simp at this
  subst hb1
  obtain ⟨e1, g1⟩ := S1_congr A hp0' h1
  obtain ⟨e2, g2⟩ := S2_congr A (le_trans hp0' g1) h2
  have hq2 : base ≤ p2.val := le_trans (le_trans hp0' g1) g2
  rw [hi, bind_ok, e1, bind_ok]
  simp only
  rw [e2, bind_ok]
  simp only
  rw [hw1, bind_ok]
  exact ⟨Or.inl rfl, fun x' hx' => by
    cases hx'; exact ⟨hq2, by simp at vw1 ⊢; omega⟩⟩

theorem unpack_congr {b b2 : Slice Std.U8} {base : Nat} (A : Agree b b2 base) {at0 len words : Std.Usize}
    (hb : base ≤ at0.val) {ws : alloc.vec.Vec encode.verify.lits.Word}
    (h : encode.verify.lits.unpack b at0 len words = ok (.Ok ws)) :
    encode.verify.lits.unpack b2 at0 len words = ok (.Ok ws) := by
  have h0 := h
  unfold encode.verify.lits.unpack at h0
  obtain ⟨e, he, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨⟨o1, p, bm, bad⟩, hl, h0⟩ := (bind_eq_ok _ _ _).mp h0
  have h0' := h0
  change (if bad = true then _ else _) = _ at h0'
  split at h0'
  · obtain ⟨_, -, h0'⟩ := (bind_eq_ok _ _ _).mp h0'
    cases Result.ok_injective h0'
  rename_i hbad
  have hbf : bad = false := by simpa using hbad
  subst hbf
  unfold encode.verify.lits.unpack
  rw [he, bind_ok, unpack_loop_congr A hb hl rfl, bind_ok]
  exact h0

/-! ## `decode_areas` on the finished image -/

/-- The finished image: `out` with the validator's tables, the reflection atoms and the linked
`.rodata` (`finish_checked`). -/
abbrev finalOf (out : encode.CompiledProgram) (v : alloc.vec.Vec Std.U8) (atoms : alloc.vec.Vec String)
    (sites : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))) : encode.CompiledProgram :=
  { out with rodata := v, reflection_atoms := atoms, reds_sites := sites, step_addrs := steps, safepoint_rets := rets }

theorem find_final (out : encode.CompiledProgram) (v atoms sites steps rets) (nm : Str) :
    encode.verify.lits.find (finalOf out v atoms sites steps rets) nm = encode.verify.lits.find out nm := by
  simp only [encode.verify.lits.find, encode.verify.lits.find_loop, encode.verify.lits.find_loop.body,
    finalOf]

private theorem branch_ok' {α} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result α
      BeamcCore.Opt.CompileError) = ok (.Continue x) := rfl

/-- **The finished image decodes to the checked literal areas.** -/
theorem decode_areas_final {out : encode.CompiledProgram} {v atoms sites steps rets}
    {pure : Std.U32} (hp : encode.verify.objlits.pure_offset out = ok (.Ok pure))
    (A : Agree (alloc.vec.Vec.deref out.rodata) (alloc.vec.Vec.deref v) pure.val)
    {d : encode.verify.lits.Decoded} (h : encode.verify.lits.decode_areas out = ok (.Ok d)) :
    encode.verify.lits.decode_areas (finalOf out v atoms sites steps rets) = ok (.Ok d) := by
  have h0 := h
  unfold encode.verify.lits.decode_areas at h0
  obtain ⟨o, ho, h0⟩ := (bind_eq_ok _ _ _).mp h0
  cases o with
  | none => obtain ⟨_, -, h0⟩ := (bind_eq_ok _ _ _).mp h0; cases Result.ok_injective h0
  | some i =>
  simp only at h0
  obtain ⟨o1, ho1, h0⟩ := (bind_eq_ok _ _ _).mp h0
  cases o1 with
  | none => obtain ⟨_, -, h0⟩ := (bind_eq_ok _ _ _).mp h0; cases Result.ok_injective h0
  | some i1 =>
  simp only at h0
  obtain ⟨pS, hpS, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨hS, hhS, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨bS, hbS, h0⟩ := (bind_eq_ok _ _ _).mp h0
  -- `pure` is this symbol's offset
  unfold encode.verify.lits.find_pure at ho
  have epure : pS.offset = pure := by
    unfold encode.verify.objlits.pure_offset encode.verify.lits.find_pure at hp
    rw [ho, bind_ok] at hp
    simp only at hp
    rw [hpS, bind_ok] at hp
    have := Result.ok_injective hp
    simpa using this
  unfold encode.verify.lits.decode_areas
  simp only [encode.verify.lits.find_pure, find_final]
  rw [ho, bind_ok]
  simp only
  rw [ho1, bind_ok]
  dsimp only [finalOf]
  rw [hpS, bind_ok, hhS, bind_ok, hbS, bind_ok]
  split at h0
  · obtain ⟨_, -, h0⟩ := (bind_eq_ok _ _ _).mp h0; cases Result.ok_injective h0
  rename_i hb1
  rw [if_neg hb1]
  obtain ⟨bS1, hbS1, h0⟩ := (bind_eq_ok _ _ _).mp h0
  rw [hbS1, bind_ok]
  split at h0
  · obtain ⟨_, -, h0⟩ := (bind_eq_ok _ _ _).mp h0; cases Result.ok_injective h0
  rename_i hb2
  rw [if_neg hb2]
  simp only [lift, bind_ok] at h0 ⊢
  obtain ⟨r, hro, h0⟩ := (bind_eq_ok _ _ _).mp h0
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h0
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h0
  | Ok ro =>
  have hbase : pure.val ≤ (UScalar.cast .Usize pS.offset).val := by
    rw [← epure, BeamcProofs.Ssa.cast_usize]
  rw [ro_words_congr A hbase hro, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h0 ⊢
  split at h0
  · rename_i h16
    rw [if_pos h16]; exact h0
  rename_i h16
  rw [if_neg h16]
  split at h0
  swap
  · rename_i h32
    rw [if_neg h32]; exact h0
  rename_i h32
  rw [if_pos h32]
  obtain ⟨i2, hi2, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨o2, ho2, h0⟩ := (bind_eq_ok _ _ _).mp h0
  rw [hi2, bind_ok, ho2, bind_ok]
  cases o2 with
  | none => exact h0
  | some sv =>
  simp only [bind_ok] at h0 ⊢
  obtain ⟨i3, hi3, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨o3, ho3, h0⟩ := (bind_eq_ok _ _ _).mp h0
  rw [hi3, bind_ok, ho3, bind_ok]
  cases o3 with
  | none => exact h0
  | some ev =>
  simp only [bind_ok] at h0 ⊢
  obtain ⟨i4, hi4, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨o4, ho4, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨bb2, hbb2, h0⟩ := (bind_eq_ok _ _ _).mp h0
  rw [hi4, bind_ok, ho4, bind_ok, hbb2, bind_ok]
  split at h0
  · rename_i hc; rw [if_pos hc]; exact h0
  rename_i hc
  rw [if_neg hc]
  obtain ⟨i6, hi6, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨o5, ho5, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨bb3, hbb3, h0⟩ := (bind_eq_ok _ _ _).mp h0
  rw [hi6, bind_ok, ho5, bind_ok, hbb3, bind_ok]
  split at h0
  · rename_i hc; rw [if_pos hc]; exact h0
  rename_i hc
  rw [if_neg hc]
  obtain ⟨i7, hi7, h0⟩ := (bind_eq_ok _ _ _).mp h0
  rw [hi7, bind_ok]
  split at h0
  · rename_i hc; rw [if_pos hc]; exact h0
  rename_i hc
  rw [if_neg hc]
  split at h0
  · rename_i hc; rw [if_pos hc]; exact h0
  rename_i hc
  rw [if_neg hc]
  obtain ⟨i9, hi9, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨i10, hi10, h0⟩ := (bind_eq_ok _ _ _).mp h0
  obtain ⟨r1, hr1, h0⟩ := (bind_eq_ok _ _ _).mp h0
  rw [hi9, bind_ok, hi10, bind_ok]
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h0
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h0
  | Ok ws =>
  have v9 := uadd hi9
  rw [unpack_congr A (by rw [v9]; omega) hr1, bind_ok]
  exact h0

/-! ## `finish_checked`: the finished image decodes to the checked areas -/

open beamc_core BeamcCore.Opt in
open BeamcProofs.Top.Orch (branch_ok branch_err residual_err) in
theorem finish_checked_record' {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : mach.PhysMachProgram) (target : Target) (c : Bool) (final : encode.CompiledProgram)
    (e1 : E) (h : BeamcCore.Orch.finish_checked ends eR mach target c = ok (.Ok final, e1)) :
    ∃ (out : encode.CompiledProgram) (w : encode.EncodeWitness)
      (sites : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
      (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))) (off : Std.Usize)
      (tail : Slice Std.U8) (lf : Bool),
      (if c then encode.verify.verify_encoded_layout_certified mach out w
        else encode.verify.verify_encoded_layout mach out w) = ok (.Ok (sites, steps, rets)) ∧
      encode.verify.export_table_offset
        { out with reds_sites := sites, step_addrs := steps, safepoint_rets := rets } = ok (some off) ∧
      BeamcCore.Attach.module_reflection.link_reflection out.rodata off tail lf
        = ok (.Ok (), final.rodata) ∧
      ∃ atoms, final = { out with rodata := final.rodata, reflection_atoms := atoms, reds_sites := sites, step_addrs := steps, safepoint_rets := rets } := by
  unfold BeamcCore.Orch.finish_checked at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r, ends1⟩, -, h⟩ := h
  cases r with
  | Err e =>
    try dsimp only at h
    simp [branch_err, residual_err] at h
  | Ok val =>
    obtain ⟨out, w⟩ := val
    simp [branch_ok] at h
    rw [bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · simp only [bind_eq_ok] at h
      obtain ⟨_, -, _, -, h⟩ := h
      simp at h
    · rename_i hne
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, if_true, if_false] at h ⊢
      all_goals
        rw [bind_eq_ok] at h
        obtain ⟨r1, hv, h⟩ := h
        cases r1 with
        | Err e =>
          try dsimp only at h
          simp [branch_err, residual_err] at h
        | Ok val1 =>
          obtain ⟨sites, steps, rets⟩ := val1
          simp [branch_ok] at h
          try dsimp only at h
          rw [bind_eq_ok] at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := h
          cases r2 with
          | Err e =>
            try dsimp only at h
            simp [branch_err, residual_err] at h
          | Ok val2 =>
            obtain ⟨atoms, tail, local_funs⟩ := val2
            simp [branch_ok] at h
            try dsimp only at h
            rw [bind_eq_ok] at h
            obtain ⟨b1, -, h⟩ := h
            split at h
            · -- the reflection-size checks (main 946ff8e3): both fail closed
              rw [bind_eq_ok] at h
              obtain ⟨i1, -, h⟩ := h
              split at h
              · simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              rw [bind_eq_ok] at h
              obtain ⟨i4, -, h⟩ := h
              split at h
              · simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              rw [bind_eq_ok] at h
              obtain ⟨o, ho, h⟩ := h
              cases o with
              | none =>
                simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              | some off =>
                simp only at h
                rw [bind_eq_ok] at h
                obtain ⟨⟨r3, v⟩, hlink, h⟩ := h
                cases r3 with
                | Ok u =>
                  try simp only at h
                  have := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
                  obtain ⟨rfl, -⟩ := this
                  cases u
                  exact ⟨out, w, sites, steps, rets, off, _, local_funs, hv, ho, hlink, atoms, rfl⟩
                | Err _ =>
                  simp [bind_eq_ok] at h
            · simp only [bind_eq_ok] at h
              obtain ⟨_, -, _, -, h⟩ := h
              simp at h


theorem export_header_spec {out : encode.CompiledProgram} {pure : Std.U32}
    (h : encode.verify.lits.export_header_before out pure = ok true) {eo : Std.Usize}
    (he : encode.verify.export_table_offset out = ok (some eo)) : eo.val + 8 ≤ pure.val := by
  unfold encode.verify.lits.export_header_before at h
  rw [he, bind_ok] at h
  simp only [lift, bind_ok] at h
  split at h
  · rename_i hle
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hb := Result.ok_injective h
    have : (8#usize).val ≤ i2.val := by simpa using hb
    have e := UScalar.sub_equiv (UScalar.cast .Usize pure) eo
    rw [hi2] at e
    have hc := BeamcProofs.Ssa.cast_usize pure
    have hle' : eo.val ≤ (UScalar.cast .Usize pure).val := hle
    simp at this e
    omega
  · cases Result.ok_injective h

theorem export_offset_final (out : encode.CompiledProgram) (sites steps rets) :
    encode.verify.export_table_offset
      { out with reds_sites := sites, step_addrs := steps, safepoint_rets := rets } =
    encode.verify.export_table_offset out := by
  first | rfl | (simp only [encode.verify.export_table_offset, encode.verify.next_symbol]; rfl)

/-- **The finished image decodes to the literal areas the certified check checked**
(`litSees_of_run`, gap 2): `finish_checked` in the certified build ran `lits::check` on the
encoding `out` (`verify_certified_lits`), and the image it returns decodes, at `beamc_pure_literals`,
to `out`'s literal areas (`decode_areas_final`). -/
theorem finish_checked_lits {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : BeamcCore.Mach.mach.PhysMachProgram) (target : BeamcCore.Opt.Target)
    (final : encode.CompiledProgram) (e1 : E)
    (h : BeamcCore.Orch.finish_checked ends eR mach target true = ok (.Ok final, e1)) :
    ∃ (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x : _),
      encode.verify.verify_encoded_layout_certified mach out w = ok (.Ok x) ∧
      encode.verify.lits.check mach out = ok (.Ok ()) ∧
      final.symbols = out.symbols ∧ final.relocs = out.relocs ∧
      final.literal_bss_size = out.literal_bss_size ∧ final.target = out.target ∧
      ∀ d, encode.verify.lits.decode_areas out = ok (.Ok d) →
        encode.verify.lits.decode_areas final = ok (.Ok d) := by
  obtain ⟨out, w, sites, steps, rets, off, tail, lf, hv, ho, hlink, atoms, hfinal⟩ :=
    finish_checked_record' ends eR mach target true final e1 h
  simp only [↓reduceIte] at hv
  have hl := BeamcProofs.EncodeVerify.Rows.verify_certified_lits mach out w _ hv
  obtain ⟨-, -, -, pure, hpo, -, -, -, -, hhdr, -⟩ := BeamcProofs.EncodeVerify.Lits.check_spec hl
  rw [export_offset_final] at ho
  have hb := export_header_spec hhdr ho
  obtain ⟨hoff, hlen, keep⟩ := BeamcProofs.Top.FinishExports.link_keep hlink
  refine ⟨out, w, _, hv, hl, by rw [hfinal], by rw [hfinal], by rw [hfinal], by rw [hfinal],
    fun d hd => ?_⟩
  rw [hfinal]
  exact decode_areas_final (v := final.rodata) hpo
    ⟨by simpa [alloc.vec.Vec.deref] using hlen, fun i hi hlt => by
      simpa [alloc.vec.Vec.deref] using keep i (by simpa [alloc.vec.Vec.deref] using hlt) (Or.inr (by omega))⟩ hd

end BeamcProofs.Top.LitSnap
