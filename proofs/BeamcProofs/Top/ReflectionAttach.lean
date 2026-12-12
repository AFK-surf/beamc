import BeamcCore.Attach.Funs
import BeamcProofs.Top.ImageOf

/-!
# Linking the reflection table (`module_reflection::link_reflection`)

`attach` links the module reflection table into `.rodata` behind the export table through
`link_reflection` (extracted, `BeamcCore/Attach`). A refusal changes nothing
(`link_reflection_err`); a success (`link_reflection_ok`) keeps every old byte outside the export
header's format word, pads with zeros to a multiple of 8, appends the tail, and writes a format
word with `REFLECTION`, without `PACKED_REFLECTION` / `COMPACT_ENTRIES`, with `LOCAL_FUNS` iff
there are local funs, and an 8-aligned displacement below `2 ^ 31`; so any reading of the export
rows that looks only outside the format word gives the same `Image` (`image_of_link_reflection`).
The rest of `attach` is `META-EXTRACT-ENCODE`.
-/

namespace BeamcProofs.Top.ReflectionAttach

open Aeneas Aeneas.Std Result
open BeamcCore.Attach

theorem bind_ok_iff {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x <;> simp

/-- A refusal leaves `.rodata` as it was. -/
theorem link_reflection_err {rodata r : alloc.vec.Vec U8} {off : Usize} {tail : Slice U8}
    {localFuns : Bool} {e : module_reflection.LinkError}
    (h : module_reflection.link_reflection rodata off tail localFuns = ok (.Err e, r)) :
    r = rodata := by
  unfold module_reflection.link_reflection at h
  simp only [bind_ok_iff, lift] at h
  repeat' (first
    | (simp only [bind_ok_iff] at h; done)
    | split at h
    | (obtain ⟨p, _, h⟩ := h; try (rcases (p : _ × _) with ⟨_, _⟩))
    | (simp only [bind_ok_iff] at h))
  all_goals first
    | exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | (simp [bind_ok_iff, Prod.exists] at h)

/-- Bytes a successful link leaves in `.rodata`: the old bytes padded with zeros to a multiple of
8, the four bytes of the format word written little-endian at `off + 4`, then the tail. -/
def linked (rodata : List U8) (off : Nat) (fmt : U32) (tail : List U8) : List U8 :=
  let pad := (8 - rodata.length % 8) % 8
  let b := fmt.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)
  ((((rodata ++ List.replicate pad 0#u8).set (off + 4) b[0]!).set (off + 5) b[1]!).set
    (off + 6) b[2]!).set (off + 7) b[3]! ++ tail

theorem export_extra_eq : module_reflection.EXPORT_EXTRA = 4#usize := by
  unfold module_reflection.EXPORT_EXTRA; rfl

theorem local_funs_eq : abi_names.tables.CODE_EXPORT_LOCAL_FUNS = 1#u32 := by
  unfold abi_names.tables.CODE_EXPORT_LOCAL_FUNS; rfl

@[step] theorem code_export_reflection_spec :
    abi_names.tables.CODE_EXPORT_REFLECTION ⦃ x => x.val = 2 ^ 31 ⦄ := by
  unfold abi_names.tables.CODE_EXPORT_REFLECTION
  step*

private theorem list_clone_u8 (xs : List U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold List.clone at ih ⊢
    simp [List.mapM_with_length, ih, Functor.map, liftFun1, core.clone.impls.CloneU8.clone]

@[step] theorem extend_from_slice_u8_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w => w.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [h, ↓reduceDIte]
  rw [list_clone_u8]
  simp [alloc.vec.Vec.from, alloc.vec.Vec.val]

theorem lor_high (x : Nat) (h : x < 2 ^ 31) : 2 ^ 31 ||| x = 2 ^ 31 + x := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this
  exact this.symm

theorem lor_one (x : Nat) (h : x % 2 = 0) : x ||| 1 = x + 1 := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) (x / 2)
  have hx : 2 ^ 1 * (x / 2) = x := by omega
  rw [hx] at this
  exact this.symm

private theorem link_reflection_spec_false (rodata : alloc.vec.Vec U8) (off : Usize) (tail : Slice U8)
    (hlen : rodata.length + 8 + tail.length ≤ Usize.max) :
    module_reflection.link_reflection rodata off tail false ⦃ res r =>
      res = .Ok () →
        off.val % 8 = 0 ∧ off.val + 8 ≤ rodata.length ∧
        rodata.length + (8 - rodata.length % 8) % 8 - off.val < 2 ^ 31 ∧
        ∃ fmt : U32,
          fmt.val = 2 ^ 31 + (rodata.length + (8 - rodata.length % 8) % 8 - off.val) +
            (if false then 1 else 0) ∧
          r.val = linked rodata.val off.val fmt tail.val ⦄ := by
  unfold module_reflection.link_reflection
  simp only [export_extra_eq, local_funs_eq]
  simp only [↓reduceIte, Bool.false_eq_true]
  step*
  all_goals try (show _ < _
                 subst_vars
                 simp only [alloc.vec.Vec.set_length]
                 have hr := congrArg List.length rodata1_post
                 simp only [List.resize_length] at hr
                 scalar_tac)
  all_goals try (show _ ≤ _
                 subst_vars
                 simp only [alloc.vec.Vec.set_length]
                 have hr := congrArg List.length rodata1_post
                 simp only [List.resize_length] at hr
                 scalar_tac)
  intro _
  have hl : rodata.len.val = rodata.length := by simp
  have h1 : ¬ i1.val < i2.val := ‹¬i1 < i2›
  have hoff : off.val % 8 = 0 := by
    have h0 : i.val = 0 := by simpa using ‹¬(i != 0#usize) = true›
    rw [h0] at i_post
    have h7 := Nat.and_two_pow_sub_one_eq_mod off.val 3
    simp at i_post h7 ⊢
    omega
  have hd : displacement.val < 2 ^ 31 := by
    have h := ‹¬displacement ≥ i7›
    clear * - h i7_post i6_post
    scalar_tac
  have hi8 : i8.val = displacement.val := by
    clear * - i8_post hd
    scalar_tac
  have hpad : aligned.val = rodata.length + (8 - rodata.length % 8) % 8 := by
    clear * - aligned_post i5_post i4_post i3_post hl
    omega
  refine ⟨hoff, by omega, by simp only [Nat.reducePow] at hd ⊢; omega, format1, ?_, ?_⟩
  · rw [format1_post, UScalar.val_or, i6_post, hi8, lor_high _ hd]
    simp only [Nat.reducePow]; omega
  · rw [rodata6_post, index_mut_back3_post, index_mut_back2_post, index_mut_back1_post,
      index_mut_back_post]
    simp only [alloc.vec.Vec.set_val_eq, rodata1_post, i15_post, i13_post, i11_post, marker_post,
      i9_post, i10_post, i12_post, i14_post, linked, hpad]
    simp [List.resize, bytes_post, Nat.add_assoc, List.take_of_length_le]

private theorem link_reflection_spec_true (rodata : alloc.vec.Vec U8) (off : Usize) (tail : Slice U8)
    (hlen : rodata.length + 8 + tail.length ≤ Usize.max) :
    module_reflection.link_reflection rodata off tail true ⦃ res r =>
      res = .Ok () →
        off.val % 8 = 0 ∧ off.val + 8 ≤ rodata.length ∧
        rodata.length + (8 - rodata.length % 8) % 8 - off.val < 2 ^ 31 ∧
        ∃ fmt : U32,
          fmt.val = 2 ^ 31 + (rodata.length + (8 - rodata.length % 8) % 8 - off.val) +
            (if true then 1 else 0) ∧
          r.val = linked rodata.val off.val fmt tail.val ⦄ := by
  unfold module_reflection.link_reflection
  simp only [export_extra_eq, local_funs_eq]
  simp only [↓reduceIte]
  step*
  all_goals try (show _ < _
                 subst_vars
                 simp only [alloc.vec.Vec.set_length]
                 have hr := congrArg List.length rodata1_post
                 simp only [List.resize_length] at hr
                 scalar_tac)
  all_goals try (show _ ≤ _
                 subst_vars
                 simp only [alloc.vec.Vec.set_length]
                 have hr := congrArg List.length rodata1_post
                 simp only [List.resize_length] at hr
                 scalar_tac)
  intro _
  have hl : rodata.len.val = rodata.length := by simp
  have h1 : ¬ i1.val < i2.val := ‹¬i1 < i2›
  have hoff : off.val % 8 = 0 := by
    have h0 : i.val = 0 := by simpa using ‹¬(i != 0#usize) = true›
    rw [h0] at i_post
    have h7 := Nat.and_two_pow_sub_one_eq_mod off.val 3
    simp at i_post h7 ⊢
    omega
  have hd : displacement.val < 2 ^ 31 := by
    have h := ‹¬displacement ≥ i7›
    clear * - h i7_post i6_post
    scalar_tac
  have hi8 : i8.val = displacement.val := by
    clear * - i8_post hd
    scalar_tac
  have hpad : aligned.val = rodata.length + (8 - rodata.length % 8) % 8 := by
    clear * - aligned_post i5_post i4_post i3_post hl
    omega
  refine ⟨hoff, by omega, by simp only [Nat.reducePow] at hd ⊢; omega, format ||| 1#u32, ?_, ?_⟩
  · rw [UScalar.val_or, format_post, UScalar.val_or, i6_post, hi8, lor_high _ hd,
      show (1#u32).val = 1 from rfl, lor_one _ (by omega)]
    simp only [Nat.reducePow]; omega
  · rw [rodata6_post, index_mut_back3_post, index_mut_back2_post, index_mut_back1_post,
      index_mut_back_post]
    simp only [alloc.vec.Vec.set_val_eq, rodata1_post, i15_post, i13_post, i11_post, marker_post,
      i9_post, i10_post, i12_post, i14_post, linked, hpad]
    simp [List.resize, bytes_post, Nat.add_assoc, List.take_of_length_le]


/-- A successful link: the export table sits 8-aligned inside `.rodata` with room for its
header; the displacement from the table to the padded end fits in 31 bits; and the new
`.rodata` is `linked` with format word `REFLECTION | displacement | LOCAL_FUNS?`. -/
theorem link_reflection_spec (rodata : alloc.vec.Vec U8) (off : Usize) (tail : Slice U8)
    (localFuns : Bool) (hlen : rodata.length + 8 + tail.length ≤ Usize.max) :
    module_reflection.link_reflection rodata off tail localFuns ⦃ res r =>
      res = .Ok () →
        off.val % 8 = 0 ∧ off.val + 8 ≤ rodata.length ∧
        rodata.length + (8 - rodata.length % 8) % 8 - off.val < 2 ^ 31 ∧
        ∃ fmt : U32,
          fmt.val = 2 ^ 31 + (rodata.length + (8 - rodata.length % 8) % 8 - off.val) +
            (if localFuns then 1 else 0) ∧
          r.val = linked rodata.val off.val fmt tail.val ⦄ := by
  cases localFuns
  · exact link_reflection_spec_false rodata off tail hlen
  · exact link_reflection_spec_true rodata off tail hlen


/-- A specification of a successful computation holds of its value. -/
private theorem spec_ok {α} {v : α} {p : α → Prop} (h : WP.spec (ok v) p) : p v := by
  simpa using h

/-! ## What `linked` keeps, writes and appends -/

section linked
variable (rodata : List U8) (off : Nat) (fmt : U32) (tail : List U8)

theorem linked_length :
    (linked rodata off fmt tail).length =
      rodata.length + (8 - rodata.length % 8) % 8 + tail.length := by
  simp [linked]

/-- Every old byte outside the format word `[off + 4, off + 8)` is kept. -/
theorem linked_kept {i : Nat} (hi : i < rodata.length) (hout : i < off + 4 ∨ off + 8 ≤ i) :
    (linked rodata off fmt tail)[i]? = rodata[i]? := by
  have hlen : i < (rodata ++ List.replicate ((8 - rodata.length % 8) % 8) 0#u8).length := by
    simp; omega
  simp only [linked]
  rw [List.getElem?_append_left (by simp; omega)]
  simp only [List.getElem?_set]
  have h1 : off + 7 ≠ i := by omega
  have h2 : off + 6 ≠ i := by omega
  have h3 : off + 5 ≠ i := by omega
  have h4 : off + 4 ≠ i := by omega
  simp only [h1, h2, h3, h4, ite_false]
  rw [List.getElem?_append_left hi]

/-- The padding up to the next multiple of 8 is zeros. -/
theorem linked_pad {i : Nat} (hlo : rodata.length ≤ i)
    (hhi : i < rodata.length + (8 - rodata.length % 8) % 8) (hoff : off + 8 ≤ rodata.length) :
    (linked rodata off fmt tail)[i]? = some 0#u8 := by
  simp only [linked]
  rw [List.getElem?_append_left (by simp; omega)]
  simp only [List.getElem?_set]
  have h1 : off + 7 ≠ i := by omega
  have h2 : off + 6 ≠ i := by omega
  have h3 : off + 5 ≠ i := by omega
  have h4 : off + 4 ≠ i := by omega
  simp only [h1, h2, h3, h4, ite_false]
  rw [List.getElem?_append_right hlo, List.getElem?_replicate]
  simp; omega

/-- The tail is appended after the padding. -/
theorem linked_tail (j : Nat) :
    (linked rodata off fmt tail)[rodata.length + (8 - rodata.length % 8) % 8 + j]? = tail[j]? := by
  simp only [linked]
  rw [List.getElem?_append_right (by simp)]
  simp

/-- The format word is written little-endian at `off + 4`. -/
theorem linked_marker {k : Nat} (hk : k < 4) (hoff : off + 8 ≤ rodata.length) :
    (linked rodata off fmt tail)[off + 4 + k]? =
      some (fmt.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[k]! := by
  simp only [linked]
  rw [List.getElem?_append_left (by simp; omega)]
  simp only [List.getElem?_set]
  have hin : off + 4 + k < rodata.length := by omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [List.length_set] <;> omega

end linked

/-- The format word's flags: `REFLECTION` (bit 31) set, `PACKED_REFLECTION` (bit 1) and
`COMPACT_ENTRIES` (bit 2) clear, `LOCAL_FUNS` (bit 0) iff `localFuns`, and the rest the
displacement, a multiple of 8. -/
theorem format_flags {fmt disp : Nat} {localFuns : Bool} (hd8 : disp % 8 = 0) (hd : disp < 2 ^ 31)
    (hf : fmt = 2 ^ 31 + disp + (if localFuns then 1 else 0)) :
    fmt / 2 ^ 31 = 1 ∧ fmt % 8 = (if localFuns then 1 else 0) ∧
      fmt % 2 ^ 31 - fmt % 8 = disp := by
  subst hf
  cases localFuns <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A successful link, in the terms of `Stmt.reflectionAttach`: the old `.rodata` bytes outside
the format word are kept, the padding is zeros, the tail is appended, and the format word has
`REFLECTION`, no `PACKED_REFLECTION` / `COMPACT_ENTRIES`, `LOCAL_FUNS` iff `localFuns`, and an
8-aligned displacement below `2 ^ 31` from the export table to the tail. -/
theorem link_reflection_ok {rodata r : alloc.vec.Vec U8} {off : Usize} {tail : Slice U8}
    {localFuns : Bool} (hlen : rodata.length + 8 + tail.length ≤ Usize.max)
    (h : module_reflection.link_reflection rodata off tail localFuns = ok (.Ok (), r)) :
    let aligned := rodata.length + (8 - rodata.length % 8) % 8
    off.val % 8 = 0 ∧ off.val + 8 ≤ rodata.length ∧
      r.length = aligned + tail.length ∧
      (∀ i, i < rodata.length → (i < off.val + 4 ∨ off.val + 8 ≤ i) → r.val[i]? = rodata.val[i]?) ∧
      (∀ i, rodata.length ≤ i → i < aligned → r.val[i]? = some 0#u8) ∧
      (∀ j, r.val[aligned + j]? = tail.val[j]?) ∧
      ∃ fmt : U32,
        (∀ k, k < 4 → r.val[off.val + 4 + k]? =
          some (fmt.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[k]!) ∧
        fmt.val / 2 ^ 31 = 1 ∧ fmt.val % 8 = (if localFuns then 1 else 0) ∧
        fmt.val % 2 ^ 31 - fmt.val % 8 = aligned - off.val ∧ (aligned - off.val) % 8 = 0 := by
  have hs := link_reflection_spec rodata off tail localFuns hlen
  rw [h] at hs
  obtain ⟨h8, hin, hd, fmt, hf, hr⟩ := (spec_ok hs) rfl
  have hd8 : (rodata.length + (8 - rodata.length % 8) % 8 - off.val) % 8 = 0 := by omega
  obtain ⟨f1, f2, f3⟩ := format_flags hd8 hd hf
  refine ⟨h8, hin, ?_, ?_, ?_, ?_, fmt, ?_, f1, f2, f3, hd8⟩
  · show r.val.length = _
    rw [hr, linked_length]
  · intro i hi hout; rw [hr]; exact linked_kept _ _ _ _ (by simpa using hi) hout
  · intro i hlo hhi; rw [hr]; exact linked_pad _ _ _ _ (by simpa using hlo) (by simpa using hhi)
      (by simpa using hin)
  · intro j; rw [hr]; simpa using linked_tail rodata.val off.val fmt tail.val j
  · intro k hk; rw [hr]; exact linked_marker _ _ _ _ hk (by simpa using hin)


/-! ## The image the runtime reads -/

/-- Two `.rodata` byte lists agree on the first `len` bytes outside the export header's format
word `[off + 4, off + 8)`. -/
def AgreeOutsideMarker (off len : Nat) (a b : List U8) : Prop :=
  ∀ i, i < len → (i < off + 4 ∨ off + 8 ≤ i) → a[i]? = b[i]?

/-- A successful link changes none of the old `.rodata` bytes outside the format word. -/
theorem link_reflection_agree {rodata r : alloc.vec.Vec U8} {off : Usize} {tail : Slice U8}
    {localFuns : Bool} (hlen : rodata.length + 8 + tail.length ≤ Usize.max)
    (h : module_reflection.link_reflection rodata off tail localFuns = ok (.Ok (), r)) :
    AgreeOutsideMarker off.val rodata.length r.val rodata.val :=
  (link_reflection_ok hlen h).2.2.2.1

/-- (c) The export rows as `Image.ofCompiled` reads them are the same before and after the link,
for any reading of `.rodata` that looks only at the old bytes outside the format word (the export
header's count and the rows, not its `extra` word): every field of the `Image` is unchanged. The
text, stack maps, reduction sites, atoms and relocations are not touched by `link_reflection`
(it takes only `.rodata`). -/
theorem image_of_link_reflection {rodata r : alloc.vec.Vec U8} {off : Usize} {tail : Slice U8}
    {localFuns : Bool} (hlen : rodata.length + 8 + tail.length ≤ Usize.max)
    (h : module_reflection.link_reflection rodata off tail localFuns = ok (.Ok (), r))
    (read : List U8 → Option (List (Nat × Nat × Nat × Nat)))
    (hread : ∀ a b, AgreeOutsideMarker off.val rodata.length a b → read a = read b)
    (t : CompiledTables) (ht : t.exports = read rodata.val) :
    Image.ofCompiled { t with exports := read r.val } = Image.ofCompiled t := by
  have he : read r.val = read rodata.val := hread _ _ (link_reflection_agree hlen h)
  rw [he, ← ht]

end BeamcProofs.Top.ReflectionAttach
