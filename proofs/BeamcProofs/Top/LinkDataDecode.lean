/-
# `LIT-AREA-LOADED` is not degenerate: the F0L object's literal areas decode

`decode_f0lit`: the extracted `encode::verify::lits::decode_areas` succeeds on the data view of the
object the certified driver writes for the F0L sample (`viewObjF0L`, `Top/F0/CompiledDataLit.lean`),
with a read-only area of three words (the tuple `{ok, 42}`: its header and two elements) and an
empty storage area. So on the joint witness `loadsImage_f0lit` the constant area `litsF0L` holds
those words at the linked `beamc_pure_literals` and `LoadsImage.litLoaded` holds non-vacuously
(`litLoaded_nondegenerate`).

`decode_areas`' loops (`find`, `ro_words`) are `partial_fixpoint`s the kernel does not evaluate;
they are run forward here, one `loop.eq_1` step at a time (`find_loop_fwd`, `ro_loop_fwd`).
-/
import BeamcProofs.Top.LinkDataWitness
import BeamcProofs.EncodeVerifyLitAreas
import BeamcProofs.EncodeVerifyExports
import BeamcProofs.ScalarEval
import BeamcProofs.Sim.BeamToSsa.LiftRegisters

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.LinkDataDecode

open BeamcCore.Verify BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok spec_iff_ok push_ok)
open BeamcProofs.Top.LinkDataWitness
open BeamcProofs.Top.F0.CompiledDataLit (viewObjF0L)

set_option maxRecDepth 100000

/-! ## Scalar and container steps, forward -/

theorem usize_add (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := (spec_iff_ok _ _).1 (Usize.add_spec (x := x) (y := y) h)
  exact ⟨z, hz, by simpa using hv⟩

theorem vec_index {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]) :=
  BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? v i (v.val[i.val])
    (List.getElem?_eq_getElem h)

theorem slice_index (s : Slice Std.U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]) := by
  unfold Slice.index_usize
  have : s[i]? = s.val[i.val]? := rfl
  rw [this, List.getElem?_eq_getElem h]

theorem vec_lt {α} (k : Usize) (v : alloc.vec.Vec α) :
    (k < alloc.vec.Vec.len v) ↔ k.val < v.val.length := by
  change k.val < (alloc.vec.Vec.len v).val ↔ _
  simp [alloc.vec.Vec.len]

theorem str_eq_ok (s : String) (t : Str) :
    ∃ r, alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t = ok r ∧
      (r = true ↔ beamc_core.utf8Bytes s = t.val) := by
  obtain ⟨r, hr⟩ : ∃ r, alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t = ok r := by
    unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq; exact ⟨_, rfl⟩
  exact ⟨r, hr, EncodeVerify.LitAreas.str_eq hr⟩

/-! ## `find`, forward -/

theorem usize_max_lt {α} (v : alloc.vec.Vec α) (k : Usize) (h : k.val < v.val.length) :
    k ≠ core.num.Usize.MAX := by
  intro e
  have := v.property
  have hk : k.val = core.num.Usize.MAX.val := by rw [e]
  simp [core.num.Usize.MAX] at hk
  scalar_tac

/-- `find`'s loop, from `found = MAX` at `i ≤ k`, stops at the first symbol `k` named `nm`. -/
theorem find_loop_fwd {out : encode.CompiledProgram} {nm : Str} {k : Usize}
    (hk : k.val < out.symbols.val.length)
    (hs : beamc_core.utf8Bytes (out.symbols.val[k.val]).name = nm.val)
    (hb : ∀ j (hj : j < k.val),
      beamc_core.utf8Bytes (out.symbols.val[j]'(by omega)).name ≠ nm.val) :
    ∀ n (i : Usize), k.val - i.val = n → i.val ≤ k.val →
      encode.verify.lits.find_loop out nm core.num.Usize.MAX i = ok k := by
  have hlen := out.symbols.property
  intro n
  induction n with
  | zero =>
    intro i hn hi
    have e : i = k := UScalar.eq_of_val_eq (by omega)
    subst e
    obtain ⟨r, hr, hre⟩ := str_eq_ok (out.symbols.val[i.val]).name nm
    have rt : r = true := hre.mpr hs
    subst rt
    obtain ⟨i2, hi2, hv2⟩ := usize_add i 1#usize (by simp; scalar_tac)
    unfold encode.verify.lits.find_loop
    rw [loop.eq_1]
    simp only [encode.verify.lits.find_loop.body]
    rw [if_pos ((vec_lt _ _).mpr hk)]
    simp only [↓reduceIte]
    rw [vec_index _ _ hk, bind_ok, hr, bind_ok]
    simp only [↓reduceIte, bind_ok]
    rw [hi2, bind_ok]
    simp only [bind_ok]
    rw [loop.eq_1]
    have ne := usize_max_lt out.symbols i hk
    simp only [encode.verify.lits.find_loop.body, if_neg ne]
    split <;> simp
  | succ n ih =>
    intro i hn hi
    have hil : i.val < out.symbols.val.length := by omega
    obtain ⟨r, hr, hre⟩ := str_eq_ok (out.symbols.val[i.val]).name nm
    have rf : r = false := by
      cases r
      · rfl
      · exact absurd (hre.mp rfl) (hb i.val (by omega))
    subst rf
    obtain ⟨i2, hi2, hv2⟩ := usize_add i 1#usize (by simp; scalar_tac)
    have rest := ih i2 (by simp at hv2; omega) (by simp at hv2; omega)
    unfold encode.verify.lits.find_loop at rest ⊢
    rw [loop.eq_1]
    simp only [encode.verify.lits.find_loop.body]
    rw [if_pos ((vec_lt _ _).mpr hil)]
    simp only [↓reduceIte]
    rw [vec_index _ _ hil, bind_ok, hr, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi2]
    exact rest

/-- `find` returns the first symbol named `nm`. -/
theorem find_fwd {out : encode.CompiledProgram} {nm : Str} (k : Usize)
    (hk : k.val < out.symbols.val.length)
    (hs : beamc_core.utf8Bytes (out.symbols.val[k.val]).name = nm.val)
    (hb : ∀ j (hj : j < k.val),
      beamc_core.utf8Bytes (out.symbols.val[j]'(by omega)).name ≠ nm.val) :
    encode.verify.lits.find out nm = ok (some k) := by
  unfold encode.verify.lits.find
  rw [find_loop_fwd hk hs hb _ 0#usize rfl (by simp), bind_ok,
    if_neg (usize_max_lt out.symbols k hk)]

/-! ## `rd32` / `rd64` / `ro_words`, forward -/

theorem rd32_fwd (t : Slice Std.U8) (p : Usize) (h : p.val + 4 ≤ t.val.length) :
    ∃ v, encode.verify.rd32 t p = ok (some v) := by
  have hl := t.property
  obtain ⟨i, hi, vi⟩ := usize_add p 4#usize (by simp; scalar_tac)
  obtain ⟨i3, hi3, v3⟩ := usize_add p 1#usize (by simp; scalar_tac)
  obtain ⟨i5, hi5, v5⟩ := usize_add p 2#usize (by simp; scalar_tac)
  obtain ⟨i7, hi7, v7⟩ := usize_add p 3#usize (by simp; scalar_tac)
  simp at vi v3 v5 v7
  unfold encode.verify.rd32
  rw [hi, bind_ok]
  have g : i ≤ Slice.len t := by
    show i.val ≤ (Slice.len t).val
    simp; omega
  dsimp only
  rw [if_pos g, slice_index t p (by omega), bind_ok, hi3, bind_ok,
    slice_index t i3 (by omega), bind_ok, hi5, bind_ok, slice_index t i5 (by omega), bind_ok,
    hi7, bind_ok, slice_index t i7 (by omega), bind_ok]
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem rd64_fwd (b : Slice Std.U8) (p : Usize) (h : p.val + 8 ≤ b.val.length) :
    ∃ v, encode.verify.lits.rd64 b p = ok (some v) := by
  have hl := b.property
  obtain ⟨lo, hlo⟩ := rd32_fwd b p (by omega)
  obtain ⟨i, hi, vi⟩ := usize_add p 4#usize (by simp; scalar_tac)
  simp at vi
  obtain ⟨hi', hhi⟩ := rd32_fwd b i (by omega)
  unfold encode.verify.lits.rd64
  rw [hlo, bind_ok, hi, bind_ok, hhi, bind_ok]
  simp only [lift, bind_ok]
  rw [BeamcProofs.ushl_ok _ _ (by decide) (by decide), bind_ok]
  exact ⟨_, rfl⟩

/-- `ro_words`' loop from word `k` with its flag set reads every word of `[base + k, base + len)`. -/
theorem ro_loop_fwd {b : Slice Std.U8} {base len : Usize}
    (hlen : len.val % 8 = 0) (hb : base.val + len.val ≤ b.val.length)
    (hm : base.val + len.val + 8 ≤ Usize.max) :
    ∀ n (ro : alloc.vec.Vec Std.U64) (k : Usize), len.val - k.val = 8 * n → k.val ≤ len.val →
      ro.val.length + n < Usize.max →
      ∃ ro', encode.verify.lits.ro_words_loop b base len ro true k = ok (ro', true) ∧
        ro'.val.length = ro.val.length + n := by
  intro n
  induction n with
  | zero =>
    intro ro k hn hk _
    obtain ⟨i, hi, vi⟩ := usize_add k 8#usize (by simp; omega)
    simp at vi
    refine ⟨ro, ?_, rfl⟩
    unfold encode.verify.lits.ro_words_loop
    rw [loop.eq_1]
    simp only [encode.verify.lits.ro_words_loop.body]
    rw [hi, bind_ok]
    have : ¬ (i ≤ len) := by
      show ¬ (i.val ≤ len.val)
      omega
    rw [if_neg this]
    simp
  | succ n ih =>
    intro ro k hn hk hro
    obtain ⟨i, hi, vi⟩ := usize_add k 8#usize (by simp; omega)
    obtain ⟨p, hp, vp⟩ := usize_add base k (by omega)
    simp at vi
    obtain ⟨w, hw⟩ := rd64_fwd b p (by omega)
    obtain ⟨ro2, hro2, vro2⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec ro w (by scalar_tac))
    obtain ⟨ro', hl, hlen'⟩ := ih ro2 i (by omega) (by omega) (by simp [vro2]; omega)
    refine ⟨ro', ?_, by rw [hlen', vro2]; simp; omega⟩
    have hbody : encode.verify.lits.ro_words_loop.body b base len ro true k =
        ok (cont (ro2, true, i)) := by
      have : i ≤ len := by
        show i.val ≤ len.val
        omega
      unfold encode.verify.lits.ro_words_loop.body
      rw [hi, bind_ok, if_pos this]
      simp only [↓reduceIte]
      rw [hp, bind_ok, hw, bind_ok]
      simp only [hro2, bind_ok]
      rfl
    unfold encode.verify.lits.ro_words_loop at hl ⊢
    rw [loop.eq_1]
    dsimp only
    rw [hbody, bind_ok]
    exact hl

/-- `ro_words` reads the `len / 8` words of `[base, base + len)`. -/
theorem ro_words_fwd {b : Slice Std.U8} {base len : Usize}
    (hlen : len.val % 8 = 0) (hb : base.val + len.val ≤ b.val.length)
    (hm : base.val + len.val + 8 ≤ Usize.max) :
    ∃ ro, encode.verify.lits.ro_words b base len = ok (.Ok ro) ∧ ro.val.length = len.val / 8 := by
  obtain ⟨q, hq, vq⟩ := UScalar.div_spec len (y := 8#usize) (by decide)
  obtain ⟨i1, hi1, vi1⟩ := usize_add base len (by omega)
  have w0 : (alloc.vec.Vec.with_capacity Std.U64 q).val.length = 0 := rfl
  obtain ⟨ro, hl, vro⟩ := ro_loop_fwd (b := b) (base := base) (len := len) hlen hb hm (len.val / 8)
    (alloc.vec.Vec.with_capacity Std.U64 q) 0#usize (by simp; omega) (by simp)
    (by rw [w0]; omega)
  have g : (i1 ≤ Slice.len b) = True := by
    apply propext; constructor
    · intro; trivial
    · intro; show i1.val ≤ (Slice.len b).val; simp; omega
  refine ⟨ro, ?_, by rw [vro, w0]; simp⟩
  unfold encode.verify.lits.ro_words
  rw [hq, bind_ok]
  dsimp only
  rw [hi1, bind_ok]
  simp only [g, decide_true]
  rw [hl, bind_ok]
  simp

/-! ## `decode_areas` on the F0L view -/

theorem view_symbols_len : viewObjF0L.symbols.val.length = 21 := by decide

theorem find_pure : encode.verify.lits.find viewObjF0L (toStr "beamc_pure_literals") = ok (some 3#usize) :=
  find_fwd 3#usize (by decide) (by decide +kernel) (by decide +kernel)

theorem find_header : encode.verify.lits.find viewObjF0L beamc_core.abi.SYM_LITERALS = ok (some 18#usize) :=
  find_fwd 18#usize (by decide) (by decide +kernel) (by decide +kernel)

/-- **`decode_areas` succeeds on the F0L object's data view**, with a read-only area of three words
and no storage. -/
theorem decode_f0lit :
    ∃ d, encode.verify.lits.decode_areas viewObjF0L = ok (.Ok d) ∧ d.areas.ro.val.length = 3 := by
  have rodlen : (alloc.vec.Vec.deref viewObjF0L.rodata).val.length = 1087 := by decide +kernel
  obtain ⟨ro, hro, vro⟩ := ro_words_fwd (b := alloc.vec.Vec.deref viewObjF0L.rodata)
    (base := 816#usize) (len := 24#usize) (by decide) (by rw [rodlen]; decide)
    (by simp; scalar_tac)
  obtain ⟨v, hv⟩ := rd32_fwd (alloc.vec.Vec.deref viewObjF0L.relro) 8#usize (by decide +kernel)
  have v24 : v.val = 24 := by
    have := EncodeVerify.Exports.rd32_some hv
    have e : BeamcProofs.Top.rdLe32 (alloc.vec.Vec.deref viewObjF0L.relro).val (8#usize : Usize).val =
        some 24 := by decide +kernel
    rw [e] at this
    exact (Option.some.inj this).symm
  refine ⟨encode.verify.lits.Decoded.mk { ro := ro, storage := alloc.vec.Vec.new _ } 0#usize 16#usize,
    ?_, vro⟩
  unfold encode.verify.lits.decode_areas encode.verify.lits.find_pure abi_names.tables.PURE_LITERALS_SYMBOL
  rw [find_pure, bind_ok]
  dsimp only
  rw [find_header, bind_ok]
  dsimp only
  rw [vec_index _ _ (by decide), bind_ok, vec_index _ _ (by decide), bind_ok]
  have sym3 : ∀ h, viewObjF0L.symbols.val[(3#usize : Usize).val]'h =
      { «name» := "beamc_pure_literals", «section» := .Rodata, offset := 816#u32, size := 24#u32,
        global := false, is_func := false } := fun _ => rfl
  have sym18 : ∀ h, viewObjF0L.symbols.val[(18#usize : Usize).val]'h =
      { «name» := "beamc_literals", «section» := .Relro, offset := 0#u32, size := 16#u32,
        global := true, is_func := false } := fun _ => rfl
  have c816 : UScalar.cast .Usize (816#u32) = 816#usize := UScalar.eq_of_val_eq (by simp)
  have c24 : UScalar.cast .Usize (24#u32) = 24#usize := UScalar.eq_of_val_eq (by simp)
  have c0 : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have c16 : UScalar.cast .Usize (16#u32) = 16#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨i8, h8, v8⟩ := usize_add 0#usize 8#usize (by simp; scalar_tac)
  have e8 : i8 = 8#usize := UScalar.eq_of_val_eq (by simpa using v8)
  subst e8
  have hv' : v = UScalar.cast .U32 (24#usize) := UScalar.eq_of_val_eq (by rw [v24]; simp)
  subst hv'
  simp only [sym3, sym18, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq, bind_ok, lift, c816, c24, c0, c16, hro,
    core.result.Result.Insts.CoreOpsTry.branch, h8, hv,
    BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  have bss : viewObjF0L.literal_bss_size.val = 0 := rfl
  simp [liftFun2, core.cmp.impls.PartialEqU32.eq, bss]

/-- **`LIT-AREA-LOADED` is not degenerate (R10)**: on the joint witness the F0L object's literal
areas decode, the read-only area has three words, and the constant area holds each of them at the
linked `beamc_pure_literals` (`litLoaded` applied to the decoded areas). -/
theorem litLoaded_nondegenerate :
    General.LoadsImageX86 (obj := objF0L) modelF0L LoadsImageWitness.noFuns
        LoadsImageWitness.bootRetBV litsF0L ∧
      ∃ d, encode.verify.lits.decode_areas viewObjF0L = ok (.Ok d) ∧ d.areas.ro.val.length = 3 ∧
        ∃ a, LitValue.symAddr modelF0L.link "beamc_pure_literals" = some a ∧
          ∀ i (w : Std.U64), d.areas.ro.val[i]? = some w →
            litsF0L (a + 8 * i) = some (UInt64.ofNat w.val) := by
  obtain ⟨d, hd, hl⟩ := decode_f0lit
  refine ⟨loadsImage_f0lit, d, hd, hl, ?_⟩
  have loaded := loadsImage_f0lit.litLoaded viewObjF0L objF0L_litProg d hd
  obtain ⟨a, ha, -, -, hw⟩ := loaded.1 (by intro e; rw [e] at hl; simp at hl)
  exact ⟨a, ha, hw⟩

end BeamcProofs.Top.LinkDataDecode
