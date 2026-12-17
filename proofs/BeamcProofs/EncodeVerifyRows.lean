/-
The encode validator's function ranges (V1b, for Front B's `retAddrInj`): when
`verify_encoded_layout` accepts, every function's text range `[text_offset, text_offset +
text_len)` lies inside `.text` and the ranges of two different functions are disjoint
(`meta::funcs_disjoint`: a byte map of `.text`, each range's bytes marked once, a byte marked twice
fails).
-/
import BeamcProofs.Top.OrchAtoms
import BeamcProofs.Lift.AtomTable
import BeamcProofs.EncodeVerify

open Aeneas Aeneas.Std Result ControlFlow
set_option maxHeartbeats 1000000

namespace BeamcProofs.EncodeVerify.Rows

open BeamcCore.Verify
open BeamcProofs.Top.Orch (bind_eq_ok loop_ind add1_ok branch_ok branch_err residual_err)

/-- Byte `x` of `.text` is in function `f`'s range. -/
def InRange (f : encode.CompiledFunc) (x : Nat) : Prop :=
  f.text_offset.val ≤ x ∧ x < f.text_offset.val + f.text_len.val

/-- Byte `x` is in the code range `r = (offset, length)`. -/
def InR (r : Std.U32 × Std.U32) (x : Nat) : Prop :=
  r.1.val ≤ x ∧ x < r.1.val + r.2.val

private theorem add_val {a b c : Std.Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; exact this.2.1

private theorem sub_val {a b c : Std.Usize} (h : a - b = ok c) : c.val = a.val - b.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this; simp at this; omega

private theorem cast_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

/-- The marking loop over one range `[start, start + len)` (inside `used`): afterwards the range is
marked and nothing else changed; if it ends `true`, it started `true` and no byte of the range was
marked before. -/
theorem mark_range (start len : Std.Usize) (used : alloc.vec.Vec Bool) (ok1 : Bool)
    (used' : alloc.vec.Vec Bool) (ok2 : Bool)
    (hb : start.val + len.val ≤ used.val.length)
    (h : encode.verify.meta.ranges_disjoint_loop0_loop0 used ok1 start len start = ok (used', ok2)) :
    used'.val.length = used.val.length ∧
    (∀ x, used'.val[x]? = if start.val ≤ x ∧ x < start.val + len.val then some true else used.val[x]?) ∧
    (ok2 = true → ok1 = true ∧ ∀ x, start.val ≤ x → x < start.val + len.val → used.val[x]? = some false) := by
  unfold encode.verify.meta.ranges_disjoint_loop0_loop0 at h
  refine loop_ind _
    (fun (z : alloc.vec.Vec Bool × Bool × Std.Usize) => start.val + len.val - z.2.2.val)
    (fun z => start.val ≤ z.2.2.val ∧ z.2.2.val ≤ start.val + len.val ∧
      z.1.val.length = used.val.length ∧
      (∀ x, z.1.val[x]? = if start.val ≤ x ∧ x < z.2.2.val then some true else used.val[x]?) ∧
      (z.2.1 = true → ok1 = true ∧ ∀ x, start.val ≤ x → x < z.2.2.val → used.val[x]? = some false))
    (fun r => r.1.val.length = used.val.length ∧
      (∀ x, r.1.val[x]? = if start.val ≤ x ∧ x < start.val + len.val then some true else used.val[x]?) ∧
      (r.2 = true → ok1 = true ∧ ∀ x, start.val ≤ x → x < start.val + len.val → used.val[x]? = some false))
    ?_ (used, ok1, start) (used', ok2) ?_ h
  · rintro ⟨u, okc, b⟩ ⟨hsb, hbe, hlen, hu, hok⟩
    dsimp only at hsb hbe hlen hu hok
    simp only [encode.verify.meta.ranges_disjoint_loop0_loop0.body]
    constructor
    · intro y hy
      obtain ⟨e, he, hy⟩ := (bind_eq_ok _ _ _).mp hy
      have hev : e.val = start.val + len.val := add_val he
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        have hb' : b.val = start.val + len.val := by
          have : ¬ b.val < e.val := hge
          omega
        rw [hb'] at hu hok
        exact ⟨hlen, hu, hok⟩
    · intro x' hx
      obtain ⟨e, he, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hev : e.val = start.val + len.val := add_val he
      split at hx
      · rename_i hlt
        have hltv : b.val < start.val + len.val := by have : b.val < e.val := hlt; omega
        obtain ⟨b1, hb1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hbl, hb1v⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hb1
        obtain ⟨okn, hokn, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨_, back⟩, hback, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨-, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback
        obtain ⟨b2, hb2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hb2v := add1_ok _ _ hb2
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        have hsetv := hset true
        refine ⟨⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩, by dsimp only; omega⟩
        · dsimp only; rw [hsetv, List.length_set]; exact hlen
        · intro x
          dsimp only
          rw [hsetv]
          by_cases hxb : x = b.val
          · subst hxb
            rw [List.getElem?_set_self hbl]
            rw [if_pos ⟨hsb, by omega⟩]
          · rw [List.getElem?_set_ne (Ne.symm hxb), hu x]
            have : (start.val ≤ x ∧ x < b.val) ↔ (start.val ≤ x ∧ x < b2.val) := by omega
            simp only [this]
        · dsimp only
          intro hokn'
          have hcases : b1 = false ∧ okc = true := by
            cases b1 <;> cases okc <;> simp_all
          obtain ⟨hb1f, hokc⟩ := hcases
          obtain ⟨h1, hfresh⟩ := hok hokc
          refine ⟨h1, fun x hx1 hx2 => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show x < b.val + 1 by omega) with hx3 | hx3
          · exact hfresh x hx1 hx3
          · subst hx3
            have hub := hu b.val
            simp only [show ¬ (start.val ≤ b.val ∧ b.val < b.val) by omega, ite_false] at hub
            rw [← hub, List.getElem?_eq_getElem hbl, ← hb1v, hb1f]
      · simp at hx
  · refine ⟨by dsimp only; omega, by dsimp only; omega, rfl, fun x => ?_, fun hok => ⟨hok, fun x h1 h2 => ?_⟩⟩
    · dsimp only; rw [if_neg (by omega)]
    · dsimp only at h2; omega

/-- What the marking has established after the first `i` functions: the map has one entry per
byte of `.text`, a byte is marked iff some earlier function's range holds it, those ranges end
inside `.text`, and two of them never share a byte. -/
def Marked (fs : List (Std.U32 × Std.U32)) (n : Nat) (u : List Bool) (i : Nat) : Prop :=
  u.length = n ∧
  (∀ x, x < n → (u[x]? = some true ∧ ∃ j, j < i ∧ ∃ hj : j < fs.length, InR fs[j] x) ∨
    (u[x]? = some false ∧ ¬ ∃ j, j < i ∧ ∃ hj : j < fs.length, InR fs[j] x)) ∧
  (∀ j (hj : j < fs.length), j < i → fs[j].1.val + fs[j].2.val ≤ n) ∧
  (∀ j k (hj : j < fs.length) (hk : k < fs.length), j < k → k < i →
    ∀ x, InR fs[j] x → ¬ InR fs[k] x)

/-- `ranges_disjoint` accepting: every range lies inside the first `n` bytes, and two different
ranges share no byte. -/
theorem ranges_disjoint_sound (nn : Std.Usize) (ranges : Slice (Std.U32 × Std.U32))
    (h : encode.verify.meta.ranges_disjoint nn ranges = ok true) :
    (∀ j (hj : j < ranges.val.length), ranges.val[j].1.val + ranges.val[j].2.val ≤ nn.val) ∧
    (∀ j k (hj : j < ranges.val.length) (hk : k < ranges.val.length), j ≠ k →
      ∀ x, InR ranges.val[j] x → ¬ InR ranges.val[k] x) := by
  unfold encode.verify.meta.ranges_disjoint at h
  obtain ⟨u0, hu0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hu0v : u0.val = List.replicate nn.val false := by
    have sp := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
      nn false rfl
    rw [hu0, Aeneas.Std.WP.spec_ok] at sp
    rw [sp]; simp [alloc.vec.Vec.new, List.resize]
  have hn : nn.val = nn.val := rfl
  unfold encode.verify.meta.ranges_disjoint_loop0 at h
  refine loop_ind _
    (fun (z : alloc.vec.Vec Bool × Bool × Std.Usize) => ranges.val.length + 1 - z.2.2.val)
    (fun z => z.2.2.val ≤ ranges.val.length ∧
      (z.2.1 = true → Marked ranges.val nn.val z.1.val z.2.2.val))
    (fun r => r = true →
      (∀ j (hj : j < ranges.val.length),
        ranges.val[j].1.val + ranges.val[j].2.val ≤ nn.val) ∧
      (∀ j k (hj : j < ranges.val.length) (hk : k < ranges.val.length), j ≠ k →
        ∀ x, InR ranges.val[j] x → ¬ InR ranges.val[k] x))
    ?_ (u0, true, 0#usize) true ?_ h rfl
  · rintro ⟨u, okc, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    simp only [encode.verify.meta.ranges_disjoint_loop0.body]
    have hlenv : (Slice.len ranges).val = ranges.val.length := by
      simp [Slice.len]
    constructor
    · intro y hy
      split at hy
      · rename_i hlt
        split at hy
        · rename_i hokc
          exfalso
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          split at hy
          · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            cases Result.ok_injective hy
          · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            split at hy
            · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
              cases Result.ok_injective hy
            · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
              obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
              cases Result.ok_injective hy
        · have hy' := Result.ok_injective hy
          simp only [done.injEq] at hy'
          subst hy'
          intro hc
          simp_all
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        intro hc
        obtain ⟨_, hmark, hends, hdisj⟩ := hinv hc
        have hall : ranges.val.length ≤ i.val := by
          have : ¬ i.val < (Slice.len ranges).val := hge
          omega
        refine ⟨fun j hj => hends j hj (by omega), ?_⟩
        intro j k hj hk hne x hxj hxk
        rcases Nat.lt_or_gt_of_ne hne with hjk | hkj
        · exact hdisj j k hj hk hjk (by omega) x hxj hxk
        · exact hdisj k j hk hj hkj (by omega) x hxk hxj
    · intro x' hx
      split at hx
      · rename_i hlt
        have hltv : i.val < ranges.val.length := by
          have : i.val < (Slice.len ranges).val := hlt
          omega
        split at hx
        · rename_i hokc
          obtain ⟨⟨c0, c1⟩, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨hci, hcfv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hcf
          obtain ⟨start, hstart, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨len, hlen, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hsv : start.val = c0.val := by
            rw [← cast_val c0]; exact congrArg UScalar.val (Result.ok_injective hstart).symm
          have hlv : len.val = c1.val := by
            rw [← cast_val c1]; exact congrArg UScalar.val (Result.ok_injective hlen).symm
          split at hx
          · obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
            have hx' := Result.ok_injective hx
            simp only [cont.injEq] at hx'
            subst hx'
            have := add1_ok _ _ hi2
            exact ⟨⟨by dsimp only; omega, fun hf => by simp at hf⟩, by dsimp only; omega⟩
          · rename_i hsn
            obtain ⟨d, hd, hx⟩ := (bind_eq_ok _ _ _).mp hx
            have hdv := sub_val hd
            split at hx
            · obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
              have hx' := Result.ok_injective hx
              simp only [cont.injEq] at hx'
              subst hx'
              have := add1_ok _ _ hi3
              exact ⟨⟨by dsimp only; omega, fun hf => by simp at hf⟩, by dsimp only; omega⟩
            · rename_i hld
              obtain ⟨⟨u1, ok2⟩, hm, hx⟩ := (bind_eq_ok _ _ _).mp hx
              obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
              have hi3v := add1_ok _ _ hi3
              have hx' := Result.ok_injective hx
              simp only [cont.injEq] at hx'
              subst hx'
              obtain ⟨hulen, hmark, hends, hdisj⟩ := hinv hokc
              have hsn' : start.val ≤ nn.val := by
                have : ¬ start.val > nn.val := hsn
                omega
              have hld' : len.val ≤ nn.val - start.val := by
                have : ¬ len.val > d.val := hld
                omega
              obtain ⟨hl1, hu1, hfresh⟩ := mark_range start len u true u1 ok2 (by omega) (hokc ▸ hm)
              refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
              dsimp only
              intro hok2
              obtain ⟨-, hfr⟩ := hfresh hok2
              have hfi : ranges.val[i.val] = (c0, c1) := hcfv.symm
              have inR : ∀ x, InR ranges.val[i.val] x ↔ (start.val ≤ x ∧ x < start.val + len.val) := by
                intro x; rw [hfi, hsv, hlv]; rfl
              refine ⟨by rw [hl1]; exact hulen, ?_, ?_, ?_⟩
              · intro x hxn
                rw [hu1 x]
                by_cases hxr : start.val ≤ x ∧ x < start.val + len.val
                · left
                  rw [if_pos hxr]
                  exact ⟨rfl, i.val, by omega, hltv, (inR x).2 hxr⟩
                · rw [if_neg hxr]
                  rcases hmark x hxn with ⟨ht, j, hj, hjl, hr⟩ | ⟨hf, hno⟩
                  · exact Or.inl ⟨ht, j, by omega, hjl, hr⟩
                  · refine Or.inr ⟨hf, ?_⟩
                    rintro ⟨j, hj, hjl, hr⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by omega) with hj' | hj'
                    · exact hno ⟨j, hj', hjl, hr⟩
                    · subst hj'
                      exact hxr ((inR x).1 hr)
              · intro j hj hji
                rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by omega) with hj' | hj'
                · exact hends j hj hj'
                · subst hj'
                  rw [hfi, ← hsv, ← hlv]; omega
              · intro j k hj hk hjk hki x hxj hxk
                rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < i.val + 1 by omega) with hk' | hk'
                · exact hdisj j k hj hk hjk hk' x hxj hxk
                · subst hk'
                  have hxr := (inR x).1 hxk
                  have hxn : x < nn.val := by
                    have := hends j hj hjk
                    unfold InR at hxj; omega
                  have hf := hfr x hxr.1 hxr.2
                  rcases hmark x hxn with ⟨ht, -⟩ | ⟨-, hno⟩
                  · rw [ht] at hf; cases hf
                  · exact hno ⟨j, hjk, hj, hxj⟩
        · simp at hx
      · simp at hx
  · refine ⟨by simp, fun _ => ?_⟩
    refine ⟨by rw [hu0v, List.length_replicate, hn], ?_, fun j _ hj => by simp at hj,
      fun j k _ _ _ hk => by simp at hk⟩
    intro x hxn
    right
    refine ⟨?_, fun ⟨j, hj, _⟩ => by simp at hj⟩
    rw [hu0v, List.getElem?_replicate]
    simp [hn, hxn]

/-- The first loop of `layout_ranges`: from `i`, it appends every remaining function's
`(text_offset, text_len)`. -/
theorem layout_ranges_loop0_ok (v : alloc.vec.Vec encode.CompiledFunc) (r : alloc.vec.Vec (Std.U32 × Std.U32))
    (i : Std.Usize) (res : alloc.vec.Vec (Std.U32 × Std.U32)) (hi : i.val ≤ v.val.length)
    (h : encode.verify.meta.layout_ranges_loop0 v r i = ok res) :
    res.val = r.val ++ (v.val.drop i.val).map (fun f => (f.text_offset, f.text_len)) := by
  unfold encode.verify.meta.layout_ranges_loop0 at h
  refine loop_ind _ (fun (z : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) => v.val.length + 1 - z.2.val)
    (fun z => z.2.val ≤ v.val.length ∧
      z.1.val ++ (v.val.drop z.2.val).map (fun f => (f.text_offset, f.text_len)) =
        r.val ++ (v.val.drop i.val).map (fun f => (f.text_offset, f.text_len)))
    (fun y => y.val = r.val ++ (v.val.drop i.val).map (fun f => (f.text_offset, f.text_len)))
    ?_ (r, i) res ⟨hi, rfl⟩ h
  rintro ⟨r', i'⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv
  simp only [encode.verify.meta.layout_ranges_loop0.body]
  have hlen : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  by_cases hlt : i' < alloc.vec.Vec.len v
  · have hltv : i'.val < v.val.length := by have : i'.val < (alloc.vec.Vec.len v).val := hlt; omega
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · intro x' hx
      obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hcfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hcf
      obtain ⟨r1, hr1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hr1v := BeamcProofs.Top.Orch.push_ok _ _ _ hr1
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi2v := add1_ok _ _ hi2
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hr1v, hi2v, ← hinv, List.drop_eq_getElem_cons hltv, hcfv]
      simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have : ¬ i'.val < v.val.length := by have : ¬ i'.val < (alloc.vec.Vec.len v).val := hlt; omega
      rw [← hinv, List.drop_eq_nil_of_le (by omega)]
      simp
    · intro x' hx
      cases Result.ok_injective hx

/-- The x-entry stub `meta::layout_ranges` reads for function `fi` (`f`): `expected_entry fi f 1`
of the target family (`a64`: AArch64, else x86-64). -/
def stubOf (a64 : Bool) (fi : Std.Usize) (f : BeamcCore.Mach.mach.PhysMachFunction) :
    Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec beamc_core.encode.FuncFixup)) :=
  if a64 then encode.aarch64.expected_entry fi f 1#u8 else encode.x86_64.expected_entry fi f 1#u8

/-- Function `fi` with an x-entry has its stub's range `(xentry, |stub|)` among `ys`. -/
def StubIn (v : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction)
    (v1 : alloc.vec.Vec encode.CompiledFunc) (a64 : Bool) (ys : List (Std.U32 × Std.U32))
    (fi : Nat) : Prop :=
  ∀ (hf : fi < v1.val.length), v1.val[fi].xentry ≠ 0#u32 →
    ∀ (fu : Std.Usize) f b fx, fu.val = fi → v.val[fi]? = some f → stubOf a64 fu f = ok (b, fx) →
      ∃ y ∈ ys, y.1 = v1.val[fi].xentry ∧ y.2.val = b.val.length

theorem StubIn.append {v v1 a64 ys fi} (h : StubIn v v1 a64 ys fi) (zs : List (Std.U32 × Std.U32)) :
    StubIn v v1 a64 (ys ++ zs) fi := by
  intro hf hx fu f b fx hfu hfv hs
  obtain ⟨y, hy, h1, h2⟩ := h hf hx fu f b fx hfu hfv hs
  exact ⟨y, List.mem_append_left _ hy, h1, h2⟩

/-- The second loop of `layout_ranges`: from `i`, if it ends accepting, it appended every remaining
function's x-entry stub range `(xentry, |expected_entry fi f 1|)` (`StubIn`). -/
theorem layout_ranges_loop1_ok (v : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction)
    (v1 : alloc.vec.Vec encode.CompiledFunc) (r : alloc.vec.Vec (Std.U32 × Std.U32)) (a64 ok0 : Bool)
    (i : Std.Usize) (res : alloc.vec.Vec (Std.U32 × Std.U32)) (okr : Bool)
    (h : encode.verify.meta.layout_ranges_loop1 v v1 r a64 ok0 i = ok (res, okr)) (hok : okr = true) :
    ∃ ys, res.val = r.val ++ ys ∧
      ∀ fi, i.val ≤ fi → fi < v1.val.length → StubIn v v1 a64 ys fi := by
  unfold encode.verify.meta.layout_ranges_loop1 at h
  have hlen : (alloc.vec.Vec.len v1).val = v1.val.length := by simp [alloc.vec.Vec.len]
  refine loop_ind _
    (fun (z : alloc.vec.Vec (Std.U32 × Std.U32) × Bool × Std.Usize) => v1.val.length + 1 - z.2.2.val)
    (fun z => i.val ≤ z.2.2.val ∧ (z.2.1 = true → ∃ ys, z.1.val = r.val ++ ys ∧
      ∀ fi, i.val ≤ fi → fi < z.2.2.val → StubIn v v1 a64 ys fi))
    (fun (y : alloc.vec.Vec (Std.U32 × Std.U32) × Bool) => y.2 = true → ∃ ys, y.1.val = r.val ++ ys ∧
      ∀ fi, i.val ≤ fi → fi < v1.val.length → StubIn v v1 a64 ys fi)
    ?_ (r, ok0, i) (res, okr) ⟨le_refl _, fun _ => ⟨[], by simp, fun fi h1 h2 => by simp only at h2; omega⟩⟩ h hok
  rintro ⟨r', ok', i'⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv
  simp only [encode.verify.meta.layout_ranges_loop1.body]
  by_cases hlt : i' < alloc.vec.Vec.len v1
  · have hltv : i'.val < v1.val.length := by have : i'.val < (alloc.vec.Vec.len v1).val := hlt; omega
    simp only [hlt, ↓reduceIte]
    cases ok'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro y hy
        cases Result.ok_injective hy
        intro hc; cases hc
      · intro x' hx
        cases Result.ok_injective hx
    · simp only [↓reduceIte, eq_self_iff_true]
      obtain ⟨ys, hys, hall⟩ := hinv rfl
      constructor
      · intro y hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · intro x' hx
        obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, hcfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hcf
        obtain ⟨⟨r1, ok2⟩, hro, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hi2v := add1_ok _ _ hi2
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro hok2
        by_cases hx0 : cf.xentry = 0#u32
        · simp only [hx0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hro
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hro)
          refine ⟨ys, hys, fun fi h1 h2 => ?_⟩
          by_cases hfi : fi < i'.val
          · exact hall fi h1 hfi
          · have : fi = i'.val := by omega
            subst this
            intro hf hxe
            exact absurd (by rw [← hcfv]; exact hx0) hxe
        · have hne : (cf.xentry != 0#u32) = true := by simpa using hx0
          simp only [hne, ↓reduceIte] at hro
          obtain ⟨len, hlenr, hro⟩ := (bind_eq_ok _ _ _).mp hro
          obtain ⟨m, hm, hro⟩ := (bind_eq_ok _ _ _).mp hro
          have hmv : m.val = 4294967295 := by
            have := Result.ok_injective hm
            subst this
            rw [cast_val]
            rfl
          by_cases hgt : len > m
          · simp only [hgt, ↓reduceIte] at hro
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hro)
            cases hok2
          · simp only [hgt, ↓reduceIte] at hro
            obtain ⟨c, hc, hro⟩ := (bind_eq_ok _ _ _).mp hro
            obtain ⟨r2, hr2, hro⟩ := (bind_eq_ok _ _ _).mp hro
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hro)
            have hlm : len.val ≤ m.val := by scalar_tac
            have hcv : c.val = len.val := by
              have := Result.ok_injective hc
              subst this
              exact BeamcProofs.Lift.AtomTable.cast_usize_u32 len (by omega)
            refine ⟨ys ++ [(cf.xentry, c)], by rw [BeamcProofs.Top.Orch.push_ok _ _ _ hr2, hys]; simp,
              fun fi h1 h2 => ?_⟩
            by_cases hfi : fi < i'.val
            · exact (hall fi h1 hfi).append _
            · have : fi = i'.val := by omega
              subst this
              intro hf _ fu f b fx hfu hfv hs
              have hfu' : fu = i' := UScalar.eq_of_val_eq hfu
              subst hfu'
              refine ⟨(cf.xentry, c), by simp, by rw [hcfv], ?_⟩
              rw [hcv]
              unfold stubOf at hs
              cases a64
              · simp only [Bool.false_eq_true, ↓reduceIte] at hlenr hs
                obtain ⟨pmf, hpmf, hlenr⟩ := (bind_eq_ok _ _ _).mp hlenr
                obtain ⟨hpl, hpmfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hpmf
                have hfp : f = pmf := by
                  rw [List.getElem?_eq_getElem hpl] at hfv
                  exact (Option.some.inj hfv).symm.trans hpmfv.symm
                subst hfp
                obtain ⟨⟨bb, ff⟩, hbb, hlenr⟩ := (bind_eq_ok _ _ _).mp hlenr
                try dsimp only at hlenr
                rw [hs] at hbb
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hbb)
                cases Result.ok_injective hlenr
                simp [alloc.vec.Vec.len]
              · simp only [↓reduceIte] at hlenr hs
                obtain ⟨pmf, hpmf, hlenr⟩ := (bind_eq_ok _ _ _).mp hlenr
                obtain ⟨hpl, hpmfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hpmf
                have hfp : f = pmf := by
                  rw [List.getElem?_eq_getElem hpl] at hfv
                  exact (Option.some.inj hfv).symm.trans hpmfv.symm
                subst hfp
                obtain ⟨⟨bb, ff⟩, hbb, hlenr⟩ := (bind_eq_ok _ _ _).mp hlenr
                try dsimp only at hlenr
                rw [hs] at hbb
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hbb)
                cases Result.ok_injective hlenr
                simp [alloc.vec.Vec.len]
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      cases Result.ok_injective hy
      intro hok'
      obtain ⟨ys, hys, hall⟩ := hinv hok'
      have : ¬ i'.val < v1.val.length := by have : ¬ i'.val < (alloc.vec.Vec.len v1).val := hlt; omega
      exact ⟨ys, hys, fun fi h1 h2 => hall fi h1 (by omega)⟩
    · intro x' hx
      cases Result.ok_injective hx

/-- `layout_ranges` returning ranges: the functions' ranges, then the x-entry stubs' (`ys`, with
`StubIn` for every function), then `beamc_xret`'s. -/
theorem layout_ranges_ok (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (e : encode.verify.Entries) (v : alloc.vec.Vec (Std.U32 × Std.U32))
    (h : encode.verify.meta.layout_ranges prog out e = ok (some v)) :
    ∃ a64 ys, core.cmp.PartialEq.ne.trait_default BeamcCore.Mach.Target.Insts.CoreCmpPartialEqTarget out.target
        BeamcCore.Opt.Target.LinuxX86_64 = ok a64 ∧
      v.val = out.funcs.val.map (fun f => (f.text_offset, f.text_len)) ++ ys ++ [e.xret] ∧
      ∀ fi, fi < out.funcs.val.length → StubIn prog.functions out.funcs a64 ys fi := by
  unfold encode.verify.meta.layout_ranges at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a64, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r2, ok1⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1
  · simp at h
  simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h
  subst h
  have e1 := layout_ranges_loop0_ok _ _ _ _ (by simp) hr1
  obtain ⟨ys, hys, hall⟩ := layout_ranges_loop1_ok _ _ _ _ _ _ _ _ hr2 rfl
  refine ⟨a64, ys, ha, ?_, fun fi hfi => hall fi (by simp) hfi⟩
  rw [BeamcProofs.Top.Orch.push_ok _ _ _ hr3, hys, e1]
  simp [alloc.vec.Vec.with_capacity]

/-- **The layout's code ranges** (`meta::check`'s `ranges_disjoint` over `layout_ranges`): when
`verify_encoded_layout` accepts, every function body, every x-entry stub (the program's own
`expected_entry fi f 1`, one range per function with an x-entry: `StubIn`) and `beamc_xret` lies
inside `.text`, no two of them share a byte, and `beamc_xret` is not at offset 0. -/
theorem layout_ranges_of_layout (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok x)) :
    ∃ (e : encode.verify.Entries) (a64 : Bool) (ys : List (Std.U32 × Std.U32)),
      core.cmp.PartialEq.ne.trait_default BeamcCore.Mach.Target.Insts.CoreCmpPartialEqTarget out.target
        BeamcCore.Opt.Target.LinuxX86_64 = ok a64 ∧
      (∀ fi, fi < out.funcs.val.length → StubIn prog.functions out.funcs a64 ys fi) ∧
      let rs := out.funcs.val.map (fun f => (f.text_offset, f.text_len)) ++ ys ++ [e.xret]
      (∀ j (hj : j < rs.length), rs[j].1.val + rs[j].2.val ≤ out.text.val.length) ∧
      (∀ j k (hj : j < rs.length) (hk : k < rs.length), j ≠ k → ∀ x, InR rs[j] x → ¬ InR rs[k] x) ∧
      e.xret.1 ≠ 0#u32 := by
  obtain ⟨a, b, e, hm⟩ := BeamcProofs.Top.Orch.verify_encoded_layout_meta prog out w x h
  obtain ⟨⟨v, hv, hd, hx0⟩, -⟩ := BeamcProofs.Top.Orch.meta_check_parts prog out a b e hm
  obtain ⟨h1, h2⟩ := ranges_disjoint_sound _ _ hd
  obtain ⟨a64, ys, ha, hvv, hall⟩ := layout_ranges_ok prog out e v hv
  have hdv : (alloc.vec.Vec.deref v).val = v.val := BeamcProofs.Top.Orch.deref_val_orch v
  have hn : (alloc.vec.Vec.len out.text).val = out.text.val.length := by simp [alloc.vec.Vec.len]
  refine ⟨e, a64, ys, ha, hall, ?_, ?_, hx0⟩
  · intro j hj
    have := h1 j (by rw [hdv, hvv]; exact hj)
    simp only [hdv, hvv, hn] at this
    exact this
  · intro j k hj hk hne x hxj hxk
    have := h2 j k (by rw [hdv, hvv]; exact hj) (by rw [hdv, hvv]; exact hk) hne x
    simp only [hdv, hvv] at this
    exact this hxj hxk

/-- **`funcs_disjoint_of_layout`**: when `verify_encoded_layout` accepts, every function's text
range lies inside `.text` and the ranges of two different functions share no byte. -/
theorem funcs_disjoint_of_layout (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok x)) :
    (∀ j (hj : j < out.funcs.val.length),
      out.funcs.val[j].text_offset.val + out.funcs.val[j].text_len.val ≤ out.text.val.length) ∧
    (∀ j k (hj : j < out.funcs.val.length) (hk : k < out.funcs.val.length), j ≠ k →
      ∀ x, InRange out.funcs.val[j] x → ¬ InRange out.funcs.val[k] x) := by
  obtain ⟨e, -, ys, -, -, h1, h2, -⟩ := layout_ranges_of_layout prog out w x h
  have hget : ∀ j (hj : j < out.funcs.val.length),
      (out.funcs.val.map (fun f => (f.text_offset, f.text_len)) ++ ys ++ [e.xret])[j]'(by simp; omega) =
        (out.funcs.val[j].text_offset, out.funcs.val[j].text_len) := by
    intro j hj
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  refine ⟨fun j hj => ?_, fun j k hj hk hne x hxj hxk => ?_⟩
  · have := h1 j (by simp; omega)
    rw [hget j hj] at this
    exact this
  · have := h2 j k (by simp; omega) (by simp; omega) hne x
    rw [hget j hj, hget k hk] at this
    exact this hxj hxk

/-- x86-64: every function `fi` with an x-entry (`xentry ≠ 0`) has its stub
`[xentry, xentry + |expected_entry fi f 1|)` inside `.text`, and no byte of it lies in any
function's text range (meaningful because the stub is never empty: `encode_xentry` always ends in a jump). -/
def XEntryOutside (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram) : Prop :=
  ∀ (fi : Std.Usize) (hfi : fi.val < out.funcs.val.length) (f : BeamcCore.Mach.mach.PhysMachFunction)
    (b : alloc.vec.Vec Std.U8) (fx : alloc.vec.Vec beamc_core.encode.FuncFixup),
    out.funcs.val[fi.val].xentry ≠ 0#u32 → prog.functions.val[fi.val]? = some f →
    encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) →
    out.funcs.val[fi.val].xentry.val + b.val.length ≤ out.text.val.length ∧
    ∀ x, out.funcs.val[fi.val].xentry.val ≤ x → x < out.funcs.val[fi.val].xentry.val + b.val.length →
      ∀ j (hj : j < out.funcs.val.length), ¬ InRange out.funcs.val[j] x

/-- **`xentryOutsideFuncs_of_layout`** (K2, `X86Owed.funcEntry`): on x86-64, when
`verify_encoded_layout` accepts, every x-entry stub lies inside `.text` and outside every
function's text range (`meta::layout_ranges` reads each stub's range from the program's own
`expected_entry fi f 1`, and `ranges_disjoint` accepted). -/
theorem xentryOutsideFuncs_of_layout (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (ht : out.target = .LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok x)) :
    XEntryOutside prog out := by
  obtain ⟨e, a64, ys, ha, hall, h1, h2, -⟩ := layout_ranges_of_layout prog out w x h
  have ha64 : a64 = false := by
    cases a64
    · rfl
    · exfalso
      rw [ht] at ha
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        BeamcCore.Mach.Target.Insts.CoreCmpPartialEqTarget.eq] at ha
  subst ha64
  intro fi hfi f b fx hx hf hs
  obtain ⟨y, hy, hy1, hy2⟩ := hall fi.val hfi hfi hx fi f b fx rfl hf (by unfold stubOf; simpa using hs)
  obtain ⟨i, hi, hyi⟩ := List.getElem_of_mem hy
  have hk : (out.funcs.val.map (fun f => (f.text_offset, f.text_len)) ++ ys ++ [e.xret])[out.funcs.val.length + i]'(by simp; omega) = y := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp [hyi]
  have hget : ∀ j (hj : j < out.funcs.val.length),
      (out.funcs.val.map (fun f => (f.text_offset, f.text_len)) ++ ys ++ [e.xret])[j]'(by simp; omega) =
        (out.funcs.val[j].text_offset, out.funcs.val[j].text_len) := by
    intro j hj
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  refine ⟨?_, fun z hz1 hz2 j hj hin => ?_⟩
  · have := h1 (out.funcs.val.length + i) (by simp; omega)
    rw [hk, hy1, hy2] at this
    exact this
  · have := h2 (out.funcs.val.length + i) j (by simp; omega) (by simp; omega) (by omega) z
    rw [hk, hget j hj] at this
    exact this ⟨by rw [hy1]; exact hz1, by rw [hy1, hy2]; exact hz2⟩ hin

/-! ## The StackMap rows at a pc -/

/-- The rows' pcs strictly increase. -/
def Increasing (rows : List beamc_core.abi.StackMapEntry) : Prop :=
  ∀ k (hk : k + 1 < rows.length), rows[k].pc_offset.val < rows[k + 1].pc_offset.val

theorem increasing_lt {rows : List beamc_core.abi.StackMapEntry} (h : Increasing rows) :
    ∀ i j (hi : i < rows.length) (hj : j < rows.length), i < j → rows[i].pc_offset.val < rows[j].pc_offset.val := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | h'
    · exact Nat.lt_trans (ih (by omega) h') (h j hj)
    · subst h'; exact h i hj

theorem rows_increasing_true (rows : Slice beamc_core.abi.StackMapEntry)
    (h : encode.verify.meta.rows_increasing rows = ok true) : Increasing rows.val := by
  unfold encode.verify.meta.rows_increasing encode.verify.meta.rows_increasing_loop at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => rows.val.length + 1 - z.2.val)
    (fun z => 1 ≤ z.2.val ∧ (z.1 = true → ∀ k (hk : k + 1 < rows.val.length), k + 1 < z.2.val →
      rows.val[k].pc_offset.val < rows.val[k + 1].pc_offset.val))
    (fun b => b = true → Increasing rows.val) ?_ (true, 1#usize) true ?_ h rfl
  · rintro ⟨okc, r⟩ ⟨hr1, hinv⟩
    dsimp only at hr1 hinv
    simp only [encode.verify.meta.rows_increasing_loop.body]
    have hlen : (Slice.len rows).val = rows.val.length := by simp [Slice.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        intro hc k hk
        have : ¬ r.val < (Slice.len rows).val := hge
        exact hinv hc k hk (by omega)
    · intro x' hx
      split at hx
      · rename_i hlt
        have hltv : r.val < rows.val.length := by have : r.val < (Slice.len rows).val := hlt; omega
        obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hi1v := sub_val hi1
        obtain ⟨a, ha, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨r1, hr1', hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hr1v := add1_ok _ _ hr1'
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        obtain ⟨hal, hav⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok ha
        obtain ⟨hbl, hbv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hb
        refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
        dsimp only
        intro hand k hk hkr
        try dsimp only at hkr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hand
        obtain ⟨hok, hab⟩ := hand
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show k + 1 < r.val + 1 by simpa [hr1v] using hkr) with h' | h'
        · exact hinv hok k hk h'
        · have hi1v' : i1.val = r.val - 1 := by rw [hi1v]; simp
          have hk1 : k = i1.val := by omega
          subst hk1
          have hrk : r.val = i1.val + 1 := by omega
          have e1 : rows.val[i1.val] = a := hav.symm
          have e2 : rows.val[i1.val + 1] = b := by
            rw [hbv]; congr 1 <;> omega
          rw [e1, e2]; exact hab
      · simp at hx
  · exact ⟨by simp, fun _ k _ hk => by simp at hk⟩

/-- `row_lower_bound` on increasing rows: every row before `k` is below `pc`, every row from `k`
on is not. -/
theorem lower_bound_spec (rows : Slice beamc_core.abi.StackMapEntry) (pc : Std.U32) (k : Std.Usize)
    (hinc : Increasing rows.val)
    (h : encode.verify.meta.row_lower_bound rows pc = ok k) :
    k.val ≤ rows.val.length ∧
    (∀ i (hi : i < rows.val.length), i < k.val → rows.val[i].pc_offset.val < pc.val) ∧
    (∀ i (hi : i < rows.val.length), k.val ≤ i → pc.val ≤ rows.val[i].pc_offset.val) := by
  unfold encode.verify.meta.row_lower_bound encode.verify.meta.row_lower_bound_loop at h
  have hlen : (Slice.len rows).val = rows.val.length := by simp [Slice.len]
  refine loop_ind _ (fun (z : Std.Usize × Std.Usize) => z.2.val - z.1.val)
    (fun z => z.1.val ≤ z.2.val ∧ z.2.val ≤ rows.val.length ∧
      (∀ i (hi : i < rows.val.length), i < z.1.val → rows.val[i].pc_offset.val < pc.val) ∧
      (∀ i (hi : i < rows.val.length), z.2.val ≤ i → pc.val ≤ rows.val[i].pc_offset.val))
    (fun r => r.val ≤ rows.val.length ∧
      (∀ i (hi : i < rows.val.length), i < r.val → rows.val[i].pc_offset.val < pc.val) ∧
      (∀ i (hi : i < rows.val.length), r.val ≤ i → pc.val ≤ rows.val[i].pc_offset.val))
    ?_ (0#usize, Slice.len rows) k ?_ h
  · rintro ⟨lo, hi⟩ ⟨hlh, hhl, hbelow, habove⟩
    dsimp only at hlh hhl hbelow habove
    simp only [encode.verify.meta.row_lower_bound_loop.body]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        have : hi.val ≤ lo.val := by have : ¬ lo.val < hi.val := hge; omega
        refine ⟨by omega, hbelow, fun i hi' hli => habove i hi' (by omega)⟩
    · intro x' hx
      split at hx
      · rename_i hlt
        have hltv : lo.val < hi.val := hlt
        obtain ⟨d, hd, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hdv := sub_val hd
        obtain ⟨h2, hh2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hh2v : h2.val = d.val / 2 := by
          obtain ⟨z, hz, hzv, -⟩ := UScalar.div_bv_spec d (y := 2#usize) (by simp)
          rw [hh2] at hz
          cases Result.ok_injective hz
          simpa using hzv
        obtain ⟨mid, hmid, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hmidv := add_val hmid
        obtain ⟨sme, hsme, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hml, hsmev⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hsme
        split at hx
        · rename_i hless
          obtain ⟨lo1, hlo1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hlo1v := add1_ok _ _ hlo1
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          have hlessv : sme.pc_offset.val < pc.val := hless
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega, ?_, by dsimp only; exact habove⟩,
            by dsimp only; omega⟩
          dsimp only
          intro i hi' hil
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < mid.val + 1 by omega) with h' | h'
          · rcases Nat.lt_or_ge i lo.val with h'' | h''
            · exact hbelow i hi' h''
            · have := increasing_lt hinc i mid.val hi' hml h'
              rw [← hsmev] at this; omega
          · subst h'; rw [← hsmev]; exact hlessv
        · rename_i hnless
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          have hgev : pc.val ≤ sme.pc_offset.val := by
            have : ¬ sme.pc_offset.val < pc.val := hnless; omega
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; exact hbelow, ?_⟩,
            by dsimp only; omega⟩
          dsimp only
          intro i hi' hmi
          rcases Nat.lt_or_ge mid.val i with h' | h'
          · have := increasing_lt hinc mid.val i hml hi' h'
            rw [← hsmev] at this; omega
          · have : i = mid.val := by omega
            subst this; rw [← hsmev]; exact hgev
      · simp at hx
  · refine ⟨by simp, by simp [hlen], fun i _ h' => by simp at h', fun i hi' h' => ?_⟩
    simp only [hlen] at h'; omega

private theorem find_first {l : List beamc_core.abi.StackMapEntry} {pc : Nat} (k : Nat) (hk : k < l.length)
    (hbefore : ∀ i (hi : i < l.length), i < k → l[i].pc_offset.val ≠ pc) (hat : l[k].pc_offset.val = pc) :
    l.find? (fun e => e.pc_offset.val == pc) = some l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hat ⊢
      simp [List.find?, hat]
    | succ k =>
      have ha : a.pc_offset.val ≠ pc := hbefore 0 (by simp) (by omega)
      have ha' : (a.pc_offset.val == pc) = false := by simp [ha]
      simp only [List.find?, ha', List.getElem_cons_succ]
      exact ih k (by simpa using hk) (fun i hi hik => by
        have := hbefore (i + 1) (by simpa using hi) (by omega)
        simpa using this) (by simpa using hat)


/-- `same_roots` accepting: the two root lists are equal. -/
theorem same_roots_true (a b : Slice beamc_core.abi.StackMapRoot)
    (h : encode.verify.meta.same_roots a b = ok true) : a.val = b.val := by
  unfold encode.verify.meta.same_roots at h
  have hla : (Slice.len a).val = a.val.length := by simp [Slice.len]
  have hlb : (Slice.len b).val = b.val.length := by simp [Slice.len]
  by_cases heq : (Slice.len a != Slice.len b) = true
  · simp only [heq, ↓reduceIte] at h
    cases Result.ok_injective h
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    have hlen : a.val.length = b.val.length := by simpa using heq
    unfold encode.verify.meta.same_roots_loop at h
    refine loop_ind _ (fun (z : Bool × Std.Usize) => a.val.length - z.2.val)
      (fun z => z.1 = true → ∀ i (hi : i < a.val.length) (hi' : i < b.val.length), i < z.2.val → a.val[i] = b.val[i])
      (fun r => r = true → a.val = b.val) ?_ (true, 0#usize) true ?_ h rfl
    · rintro ⟨sm, i⟩ hinv
      dsimp only at hinv
      simp only [encode.verify.meta.same_roots_loop.body]
      constructor
      · intro y hy
        split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
        · rename_i hge
          have hy' := Result.ok_injective hy
          simp only [done.injEq] at hy'
          subst hy'
          intro hc
          apply List.ext_getElem hlen
          intro j hj hj'
          exact hinv hc j hj hj' (by have : ¬ i.val < (Slice.len a).val := hge; omega)
      · intro x' hx
        split at hx
        · rename_i hlt
          obtain ⟨ra, hra, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨rb, hrb, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨i5, hi5, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨i7, hi7, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨i9, hi9, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨i10, hi10, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hi10v := add1_ok _ _ hi10
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          obtain ⟨hal, hav⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hra
          obtain ⟨hbl, hbv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hrb
          refine ⟨?_, by dsimp only; omega⟩
          dsimp only
          intro hand j hj hj' hji
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hand
          obtain ⟨⟨⟨hsm, hloc⟩, hroot⟩, hslot⟩ := hand
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by omega) with h' | h'
          · exact hinv hsm j hj hj' h'
          · subst h'
            rw [← hav, ← hbv]
            have c3 := Result.ok_injective hi3
            have c5 := Result.ok_injective hi5
            have c7 := Result.ok_injective hi7
            have c9 := Result.ok_injective hi9
            subst c3 c5 c7 c9
            cases ra with
            | mk la ka sa =>
            cases rb with
            | mk lb kb sb =>
            simp only at hloc hroot hslot ⊢
            subst hslot
            cases la <;> cases lb <;> cases ka <;> cases kb <;> first | rfl | exact absurd hloc (by decide) | exact absurd hroot (by decide)
        · simp at hx
    · intro _ j _ _ hj; simp at hj

/-- `row_at_is` accepting on increasing rows: the first row whose pc is `pc` (the runtime's lookup)
has frame size `frame` and exactly the roots `roots`. -/
theorem row_at_is_true (rows : Slice beamc_core.abi.StackMapEntry) (pc : Std.U32) (frame : Std.U16)
    (roots : Slice beamc_core.abi.StackMapRoot) (hinc : Increasing rows.val)
    (h : encode.verify.meta.row_at_is rows pc frame roots = ok true) :
    ∃ e, rows.val.find? (fun e => e.pc_offset.val == pc.val) = some e ∧ e.frame_size = frame ∧
      e.roots.val = roots.val := by
  unfold encode.verify.meta.row_at_is at h
  obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hkl, hbelow, -⟩ := lower_bound_spec rows pc k hinc hk
  by_cases hck : k < Slice.len rows
  · simp only [hck, ↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hkv, hsv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hs
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    have h' := Result.ok_injective h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨hpc, hfr⟩, hbt⟩ := h'
    subst hbt
    refine ⟨s, ?_, hfr, by have := same_roots_true _ _ hb; rwa [BeamcProofs.Top.Orch.deref_val_orch] at this⟩
    rw [hsv]
    exact find_first k.val hkv (fun i hi hik => by have := hbelow i hi hik; omega)
      (by rw [← hsv, hpc])
  · simp only [hck, ↓reduceIte] at h
    cases Result.ok_injective h

/-- `has_row_at` refusing on increasing rows: the runtime's lookup at `pc` finds no row. -/
theorem has_row_at_false (out : encode.CompiledProgram) (pc : Std.U32)
    (hinc : Increasing out.stack_maps.val)
    (h : encode.verify.meta.has_row_at out pc = ok false) :
    BeamcProofs.EncodeVerify.stackMapOf out pc.val = none := by
  unfold encode.verify.meta.has_row_at at h
  obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  have hinc' : Increasing (alloc.vec.Vec.deref out.stack_maps).val := by
    rw [BeamcProofs.Top.Orch.deref_val_orch]; exact hinc
  obtain ⟨hkl, hbelow, habove⟩ := lower_bound_spec _ pc k hinc' hk
  simp only [BeamcProofs.Top.Orch.deref_val_orch] at hkl hbelow habove
  unfold BeamcProofs.EncodeVerify.stackMapOf
  rw [List.find?_eq_none]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  simp only [beq_iff_eq]
  intro heq
  rcases Nat.lt_or_ge i k.val with hik | hik
  · have := hbelow i hi hik; omega
  · by_cases hck : k < alloc.vec.Vec.len out.stack_maps
    · simp only [hck, ↓reduceIte] at h
      obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hkv, hsv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hs
      have h' := Result.ok_injective h
      simp only [decide_eq_false_iff_not] at h'
      have hne : s.pc_offset.val ≠ pc.val := fun e => h' (by scalar_tac)
      rcases Nat.lt_or_ge k.val i with hki | hki
      · have := increasing_lt hinc k.val i hkv hi hki
        have := habove k.val hkv (Nat.le_refl _)
        rw [← hsv] at *; omega
      · have : i = k.val := by omega
        subst this; rw [← hsv] at heq; exact hne heq
    · have : ¬ k.val < out.stack_maps.val.length := by
        have : ¬ k.val < (alloc.vec.Vec.len out.stack_maps).val := hck; simpa [alloc.vec.Vec.len] using this
      omega

/-- `kept_rows_ok` accepting: every kept safepoint `si` of `f` (`!any[si] || needed[si]`) has its
row at its pc `sp_pcs[sp_base + si]`, by `row_at_is`, with `f`'s frame size and its roots. -/
theorem kept_rows_ok_sound (rows : Slice beamc_core.abi.StackMapEntry)
    (f : BeamcCore.Mach.mach.PhysMachFunction) (sp_pcs : Slice Std.U32) (sp_base : Std.Usize)
    (any needed : Slice Bool)
    (h : encode.verify.meta.kept_rows_ok rows f sp_pcs sp_base any needed = ok true) :
    ∀ si (hs : si < f.safepoints.val.length) (hp : sp_base.val + si < sp_pcs.val.length)
      (ha : si < any.val.length) (hn : si < needed.val.length),
      (!any.val[si] || needed.val[si]) = true →
      encode.verify.meta.row_at_is rows sp_pcs.val[sp_base.val + si]
        (UScalar.cast .U16 f.frame_size) (alloc.vec.Vec.deref f.safepoints.val[si].roots) = ok true := by
  unfold encode.verify.meta.kept_rows_ok encode.verify.meta.kept_rows_ok_loop at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => f.safepoints.val.length + 1 - z.2.val)
    (fun z => z.1 = true → ∀ si (hs : si < f.safepoints.val.length)
      (hp : sp_base.val + si < sp_pcs.val.length) (ha : si < any.val.length)
      (hn : si < needed.val.length), si < z.2.val →
      (!any.val[si] || needed.val[si]) = true →
      encode.verify.meta.row_at_is rows sp_pcs.val[sp_base.val + si]
        (UScalar.cast .U16 f.frame_size) (alloc.vec.Vec.deref f.safepoints.val[si].roots) = ok true)
    (fun b => b = true → ∀ si (hs : si < f.safepoints.val.length)
      (hp : sp_base.val + si < sp_pcs.val.length) (ha : si < any.val.length)
      (hn : si < needed.val.length),
      (!any.val[si] || needed.val[si]) = true →
      encode.verify.meta.row_at_is rows sp_pcs.val[sp_base.val + si]
        (UScalar.cast .U16 f.frame_size) (alloc.vec.Vec.deref f.safepoints.val[si].roots) = ok true)
    ?_ (true, 0#usize) true ?_ h rfl
  · rintro ⟨okc, r⟩ hinv
    dsimp only at hinv
    simp only [encode.verify.meta.kept_rows_ok_loop.body]
    have hlen : (alloc.vec.Vec.len f.safepoints).val = f.safepoints.val.length := by
      simp [alloc.vec.Vec.len]
    constructor
    · intro y hy
      by_cases hlt : r < alloc.vec.Vec.len f.safepoints
      · simp only [hlt, ↓reduceIte] at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · simp only [hlt, ↓reduceIte] at hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        intro hc si hs hp ha hn hk
        have : ¬ r.val < (alloc.vec.Vec.len f.safepoints).val := hlt
        exact hinv hc si hs hp ha hn (by omega) hk
    · intro x' hx
      by_cases hlt : r < alloc.vec.Vec.len f.safepoints
      · simp only [hlt, ↓reduceIte] at hx
        have hltv : r.val < f.safepoints.val.length := by
          have : r.val < (alloc.vec.Vec.len f.safepoints).val := hlt; omega
        obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hi1v := add_val hi1
        obtain ⟨pc, hpc, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b1, hb1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨fr, hfr, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨ms, hms, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨rok, hrok, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨r1, hr1', hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hr1v := add1_ok _ _ hr1'
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        obtain ⟨hpcl, hpcv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hpc
        obtain ⟨hbl, hbv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hb
        obtain ⟨hb1l, hb1v⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hb1
        obtain ⟨hmsl, hmsv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hms
        have hfrv : fr = UScalar.cast .U16 f.frame_size := by
          simp only [lift] at hfr; exact (Result.ok_injective hfr).symm
        refine ⟨?_, by dsimp only; omega⟩
        dsimp only
        intro hand si hs hp ha hn hsi hk
        simp only [Bool.and_eq_true] at hand
        obtain ⟨hok, hcur⟩ := hand
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show si < r.val + 1 by omega) with h' | h'
        · exact hinv hok si hs hp ha hn h' hk
        · subst h'
          have e1 : sp_pcs.val[sp_base.val + r.val] = pc := by
            rw [hpcv]; congr 1; omega
          have e2 : any.val[r.val] = b := hbv.symm
          have e3 : needed.val[r.val] = b1 := hb1v.symm
          have e4 : f.safepoints.val[r.val] = ms := hmsv.symm
          rw [e1, e4, ← hfrv]
          rw [e2, e3] at hk
          clear hinv
          revert hcur hrok hk
          cases b <;> cases b1 <;> cases rok <;> simp
      · simp only [hlt, ↓reduceIte] at hx
        cases Result.ok_injective hx
  · intro hc si hs hp ha hn hsi; simp at hsi

/-- `expect_rows` accepting function `fi`: the compiled function record `fi` has the Mach function's
arity (`function record differs`). -/
theorem expect_rows_arity (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (fi : Std.Usize) (sp_pcs : Slice Std.U32) (sp_base : Std.Usize)
    (sm : alloc.vec.Vec encode.verify.meta.SmRow) (ln : alloc.vec.Vec encode.verify.meta.LnRow)
    (sm' : alloc.vec.Vec encode.verify.meta.SmRow) (ln' : alloc.vec.Vec encode.verify.meta.LnRow)
    (h : encode.verify.meta.expect_rows prog out fi sp_pcs sp_base sm ln =
      ok (core.result.Result.Ok (), sm', ln')) :
    ∃ (hfi : fi.val < prog.functions.val.length) (c : encode.CompiledFunc),
      out.funcs.val[fi.val]? = some c ∧ c.arity = prog.functions.val[fi.val].arity := by
  unfold encode.verify.meta.expect_rows at h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hfl, hfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hf
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hcl, hcv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hc
  refine ⟨hfl, c, by rw [hcv]; exact List.getElem?_eq_getElem hcl, ?_⟩
  rw [← hfv]
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hne
  exact UScalar.eq_of_val_eq (by simpa using hne)

/-- `expect_rows` accepting function `fi`: its safepoint references and `kept_rows_ok`'s verdict
on the program's StackMap rows (true), and `f`'s frame size fits a StackMap row. -/
theorem expect_rows_ok (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (fi : Std.Usize) (sp_pcs : Slice Std.U32) (sp_base : Std.Usize)
    (sm : alloc.vec.Vec encode.verify.meta.SmRow) (ln : alloc.vec.Vec encode.verify.meta.LnRow)
    (sm' : alloc.vec.Vec encode.verify.meta.SmRow) (ln' : alloc.vec.Vec encode.verify.meta.LnRow)
    (h : encode.verify.meta.expect_rows prog out fi sp_pcs sp_base sm ln =
      ok (core.result.Result.Ok (), sm', ln')) :
    ∃ (hfi : fi.val < prog.functions.val.length) (any needed : alloc.vec.Vec Bool),
      encode.verify.meta.safepoint_refs (alloc.vec.Vec.deref prog.functions.val[fi.val].ops)
        (alloc.vec.Vec.len prog.functions.val[fi.val].safepoints) = ok (any, needed) ∧
      encode.verify.meta.kept_rows_ok (alloc.vec.Vec.deref out.stack_maps) prog.functions.val[fi.val]
        sp_pcs sp_base (alloc.vec.Vec.deref any) (alloc.vec.Vec.deref needed) = ok true ∧
      prog.functions.val[fi.val].frame_size.val ≤ 65535 := by
  unfold encode.verify.meta.expect_rows at h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hfl, hfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hf
  obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨hfl, ?_⟩
  rw [← hfv]
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  obtain ⟨mx, hmx, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hfr
  have hmxv : mx.val = 65535 := by
    simp only [lift] at hmx
    have := (Result.ok_injective hmx).symm
    subst this
    first
      | rfl
      | decide
      | simp [core.convert.num.FromU32U16.from, core.num.U16.MAX]
      | (simp [core.convert.num.FromU32U16.from, core.num.U16.MAX, UScalar.cast]; rfl)
  have hfr' : f.frame_size.val ≤ 65535 := by
    first
      | scalar_tac
      | (have : ¬ f.frame_size.val > mx.val := by simpa using hfr
         omega)
  obtain ⟨ln1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨any, needed⟩, hsr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rows_ok, hrows, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm1, ln2, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨any, needed, hsr, ?_, hfr'⟩
  try dsimp only at h
  cases rows_ok
  · exfalso
    cases ok1
    · (first | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h) | (simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h) | simp_all)
    · (first | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h) | (simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h) | simp_all)
  · exact hrows

/-- Entry `j` of function `fi`'s row of `safepoint_rows`: safepoint `j`'s pc
`sp_pcs[sp_bases[fi] + j]` and whether its row is kept, `!any[j] || needed[j]`. -/
def RowAt (sp_pcs : List Std.U32) (sp_bases : List Std.Usize) (fi : Nat) (any needed : List Bool)
    (row : List (Std.U32 × Bool)) (j : Nat) : Prop :=
  ∃ (hb : fi < sp_bases.length) (hp : sp_bases[fi].val + j < sp_pcs.length) (ha : j < any.length)
    (hn : j < needed.length),
    row[j]? = some (sp_pcs[sp_bases[fi].val + j], (¬ any[j]) || needed[j])

/-- Entry `j` of a row of `safepoint_rows`, when not kept, returns where `out` has no row
(`has_row_at` refuses). -/
def NoClash (out : encode.CompiledProgram) (row : List (Std.U32 × Bool)) (j : Nat) : Prop :=
  ∀ e, row[j]? = some e → e.2 = false → encode.verify.meta.has_row_at out e.1 = ok false

private theorem push_get_left {α} {l : List α} {x : α} {j : Nat} (h : j < l.length) :
    (l ++ [x])[j]? = l[j]? := List.getElem?_append_left h

private theorem push_get_last {α} {l : List α} {x : α} : (l ++ [x])[l.length]? = some x := by
  simp

/-- The inner loop of `safepoint_rows` (function `fi`, safepoints `v`), from an empty row: the row
it builds has one `RowAt` entry per safepoint, each `NoClash` when it ends with no clash. -/
theorem safepoint_rows_inner (out : encode.CompiledProgram) (sp_pcs : Slice Std.U32)
    (sp_bases : Slice Std.Usize) (clash : Bool) (fi : Std.Usize)
    (v : alloc.vec.Vec BeamcCore.Mach.mach.MachSafepoint) (any needed : alloc.vec.Vec Bool)
    (row : alloc.vec.Vec (Std.U32 × Bool)) (hrow : row.val = [])
    (clash' : Bool) (row' : alloc.vec.Vec (Std.U32 × Bool))
    (h : encode.verify.meta.safepoint_rows_loop0_loop0 out sp_pcs sp_bases clash fi v any needed
      row 0#usize = ok (clash', row')) :
    row'.val.length = v.val.length ∧
    (∀ j < v.val.length, RowAt sp_pcs.val sp_bases.val fi.val any.val needed.val row'.val j) ∧
    (clash' = false → (clash = false ∧ ∀ j < v.val.length, NoClash out row'.val j)) := by
  unfold encode.verify.meta.safepoint_rows_loop0_loop0 at h
  refine loop_ind _ (fun (z : Bool × alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) => v.val.length + 1 - z.2.2.val)
    (fun z => z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ v.val.length ∧
      (∀ j < z.2.2.val, RowAt sp_pcs.val sp_bases.val fi.val any.val needed.val z.2.1.val j) ∧
      (z.1 = false → (clash = false ∧ ∀ j < z.2.2.val, NoClash out z.2.1.val j)))
    (fun (y : Bool × alloc.vec.Vec (Std.U32 × Bool)) => y.2.val.length = v.val.length ∧
      (∀ j < v.val.length, RowAt sp_pcs.val sp_bases.val fi.val any.val needed.val y.2.val j) ∧
      (y.1 = false → (clash = false ∧ ∀ j < v.val.length, NoClash out y.2.val j)))
    ?_ (clash, row, 0#usize) (clash', row') ?_ h
  · rintro ⟨c, r, si⟩ ⟨hlen, hle, hrows, hnc⟩
    dsimp only at hlen hle hrows hnc
    simp only [encode.verify.meta.safepoint_rows_loop0_loop0.body]
    have hvl : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
    constructor
    · intro y hy
      by_cases hlt : si < alloc.vec.Vec.len v
      · simp only [hlt, ↓reduceIte] at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · simp only [hlt, ↓reduceIte] at hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        have : ¬ si.val < (alloc.vec.Vec.len v).val := hlt
        have hsi : si.val = v.val.length := by omega
        rw [hsi] at hlen hrows hnc
        exact ⟨hlen, hrows, hnc⟩
    · intro x' hx
      by_cases hlt : si < alloc.vec.Vec.len v
      · simp only [hlt, ↓reduceIte] at hx
        have hltv : si.val < v.val.length := by
          have : si.val < (alloc.vec.Vec.len v).val := hlt; omega
        obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hi2v := add_val hi2
        obtain ⟨pc, hpc, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b1, hb1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hit, hhit, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨row1, hrow1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨si1, hsi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hsi1v := add1_ok _ _ hsi1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        have hpush := BeamcProofs.Top.Orch.push_ok _ _ _ hrow1
        obtain ⟨hi1l, hi1v⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hi1
        obtain ⟨hpcl, hpcv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hpc
        obtain ⟨hbl, hbv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hb
        obtain ⟨hb1l, hb1v⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hb1
        dsimp only
        rw [hpush]
        refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega, by omega, ?_, ?_⟩,
          by omega⟩
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < si.val + 1 by omega) with h' | h'
          · obtain ⟨hb', hp', ha', hn', he⟩ := hrows j h'
            exact ⟨hb', hp', ha', hn', by rw [push_get_left (by omega)]; exact he⟩
          · subst h'
            have hp' : sp_bases.val[fi.val].val + si.val < sp_pcs.val.length := by
              rw [← hi1v]; omega
            refine ⟨hi1l, hp', hbl, hb1l, ?_⟩
            have hget : ∀ x, (r.val ++ [x])[si.val]? = some x := fun x => by
              rw [← hlen]; exact push_get_last
            rw [hget]
            subst hpcv hbv hb1v
            simp only [hi2v, hi1v]
        · intro hc
          simp only [Bool.or_eq_false_iff] at hc
          obtain ⟨hc0, hc1⟩ := hc
          obtain ⟨hcl, hnc⟩ := hnc hc0
          refine ⟨hcl, ?_⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < si.val + 1 by omega) with h' | h'
          · intro e he
            rw [push_get_left (by omega)] at he
            exact hnc j h' e he
          · subst h'
            intro e he hk
            rw [← hlen, push_get_last] at he
            cases Option.some.inj he
            dsimp only at hk ⊢
            rw [hk] at hc1
            revert hc1 hhit
            cases hit <;> simp
      · simp only [hlt, ↓reduceIte] at hx
        cases Result.ok_injective hx
  · refine ⟨by simp [hrow], by simp, fun j hj => by simp at hj, fun hc => ⟨hc, fun j hj => by simp at hj⟩⟩

/-- Function `k`'s row of `safepoint_rows`, with its safepoint references. -/
def FnRow (out : encode.CompiledProgram) (sp_pcs : List Std.U32) (sp_bases : List Std.Usize)
    (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (row : List (Std.U32 × Bool)) : Prop :=
  ∃ any needed : alloc.vec.Vec Bool,
    encode.verify.meta.safepoint_refs (alloc.vec.Vec.deref f.ops) (alloc.vec.Vec.len f.safepoints) =
      ok (any, needed) ∧
    row.length = f.safepoints.val.length ∧
    (∀ j < f.safepoints.val.length, RowAt sp_pcs sp_bases k any.val needed.val row j) ∧
    (∀ j < f.safepoints.val.length, NoClash out row j) ∧
    needed.val[f.safepoints.val.length]? = some false

/-- `safepoint_rows` accepting: one row per function, each a `FnRow` (every entry its safepoint's
pc and kept flag, and every entry not kept returning where `out` has no row). -/
theorem safepoint_rows_ok (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (sp_pcs : Slice Std.U32) (sp_bases : Slice Std.Usize)
    (rows : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.meta.safepoint_rows prog out sp_pcs sp_bases = ok (core.result.Result.Ok rows)) :
    rows.val.length = prog.functions.val.length ∧
    ∀ k (hk : k < prog.functions.val.length) (hr : k < rows.val.length),
      FnRow out sp_pcs.val sp_bases.val prog.functions.val[k] k rows.val[k].val := by
  unfold encode.verify.meta.safepoint_rows at h
  obtain ⟨⟨rows1, clash⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  cases clash
  case true =>
    exfalso
    (first | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h) | (simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h) | simp_all)
  try simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨be, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases be
  · exfalso
    try simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  try simp only [↓reduceIte] at h
  have h' := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h'
  subst h'
  unfold encode.verify.meta.safepoint_rows_loop0 at hl
  refine loop_ind _
    (fun (z : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)) × Bool × Std.Usize) =>
      prog.functions.val.length + 1 - z.2.2.val)
    (fun z => z.1.val.length = z.2.2.val ∧ z.2.2.val ≤ prog.functions.val.length ∧
      (z.2.1 = false → ∀ k (hk : k < prog.functions.val.length) (hr : k < z.1.val.length),
        FnRow out sp_pcs.val sp_bases.val prog.functions.val[k] k z.1.val[k].val))
    (fun (y : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)) × Bool) => y.2 = false →
      y.1.val.length = prog.functions.val.length ∧
      ∀ k (hk : k < prog.functions.val.length) (hr : k < y.1.val.length),
        FnRow out sp_pcs.val sp_bases.val prog.functions.val[k] k y.1.val[k].val)
    ?_ _ (rows1, false) ?_ hl rfl
  · rintro ⟨rs, c, fi⟩ ⟨hlen, hle, hinv⟩
    dsimp only at hlen hle hinv
    simp only [encode.verify.meta.safepoint_rows_loop0.body]
    have hvl : (alloc.vec.Vec.len prog.functions).val = prog.functions.val.length := by
      simp [alloc.vec.Vec.len]
    constructor
    · intro y hy
      by_cases hlt : fi < alloc.vec.Vec.len prog.functions
      · simp only [hlt, ↓reduceIte] at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · simp only [hlt, ↓reduceIte] at hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        have : ¬ fi.val < (alloc.vec.Vec.len prog.functions).val := hlt
        intro hc
        exact ⟨by dsimp only; omega, hinv hc⟩
    · intro x' hx
      by_cases hlt : fi < alloc.vec.Vec.len prog.functions
      · simp only [hlt, ↓reduceIte] at hx
        have hltv : fi.val < prog.functions.val.length := by
          have : fi.val < (alloc.vec.Vec.len prog.functions).val := hlt; omega
        obtain ⟨f, hf, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hfl, hfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hf
        obtain ⟨⟨any, needed⟩, hsr, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨bs, hbs, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hbsl, hbsv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hbs
        obtain ⟨⟨c1, row1⟩, hin, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨rs1, hrs1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hfi1v := add1_ok _ _ hfi1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        have hpush := BeamcProofs.Top.Orch.push_ok _ _ _ hrs1
        obtain ⟨hrl, hrr, hrn⟩ := safepoint_rows_inner out sp_pcs sp_bases (c || bs) fi f.safepoints any needed
          _ (by simp [alloc.vec.Vec.with_capacity]) c1 row1 hin
        dsimp only
        refine ⟨⟨by rw [hpush]; simp only [List.length_append, List.length_singleton]; omega,
          by omega, ?_⟩, by omega⟩
        intro hc1 k hk hr
        obtain ⟨hc0', hnc⟩ := hrn hc1
        simp only [Bool.or_eq_false_iff] at hc0'
        obtain ⟨hc0, hbs0⟩ := hc0'
        have hr' : k < rs.val.length + 1 := by rw [hpush] at hr; simpa using hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h' | h'
        · have e : rs1.val[k] = rs.val[k] := by
            simp only [hpush]; exact List.getElem_append_left h'
          rw [e]
          exact hinv hc0 k hk h'
        · subst h'
          have e : rs1.val[rs.val.length] = row1 := by
            simp only [hpush]; simp
          rw [e]
          have hfk : prog.functions.val[rs.val.length] = f := by
            rw [hfv]; congr 1 <;> omega
          rw [hfk]
          have hfi : fi.val = rs.val.length := hlen.symm
          rw [hfi] at hrr
          refine ⟨any, needed, hsr, hrl, hrr, hnc, ?_⟩
          have hsl : (alloc.vec.Vec.len f.safepoints).val = f.safepoints.val.length := by
            simp [alloc.vec.Vec.len]
          rw [← hsl, List.getElem?_eq_getElem hbsl, ← hbsv, hbs0]
      · simp only [hlt, ↓reduceIte] at hx
        cases Result.ok_injective hx
  · exact ⟨by simp [alloc.vec.Vec.with_capacity], by simp, fun _ k _ hr => by
      simp [alloc.vec.Vec.with_capacity] at hr⟩

/-- `finish_walk_sites` accepting: `meta::check` and `safepoint_rows` both accepted, on the same
safepoint pcs and bases, and the returned safepoint rows are `safepoint_rows`'. -/
theorem finish_walk_sites_rows (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (wit : encode.EncodeWitness)
    (chunks : alloc.vec.Vec encode.verify.WalkChunk) (x)
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok x)) :
    ∃ a b e, encode.verify.meta.check prog out a b e = ok (.Ok ()) ∧
      encode.verify.meta.safepoint_rows prog out a b = ok (.Ok x.2.2.2.2) := by
  unfold encode.verify.finish_walk_sites at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨labelBases, spBases⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨spPcs1, seen1, master, mout1, entries, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  · split at h
    · qok h1 v1
      qok h2 v2
      try dsimp only at h
      obtain ⟨⟨rr, m1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      qbr rr val
      qok h3 v3
      qok h4 v4
      qok h5 v5
      qok h6 v6
      qok h7 v7
      qok h8 v8
      qok h9 v9
      have hx := Result.ok_injective h
      simp only [core.result.Result.Ok.injEq] at hx
      subst hx
      cases v5
      exact ⟨_, _, _, h5, h9⟩
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h

/-- What `expect_rows` accepting function `k` gives (`expect_rows_ok`), with its safepoint base
`sp_bases[k]`. -/
def ExpectOk (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (sp_pcs : Slice Std.U32) (sp_bases : Slice Std.Usize) (k : Nat) : Prop :=
  ∃ (hk : k < prog.functions.val.length) (hb : k < sp_bases.val.length) (any needed : alloc.vec.Vec Bool),
    encode.verify.meta.safepoint_refs (alloc.vec.Vec.deref prog.functions.val[k].ops)
      (alloc.vec.Vec.len prog.functions.val[k].safepoints) = ok (any, needed) ∧
    encode.verify.meta.kept_rows_ok (alloc.vec.Vec.deref out.stack_maps) prog.functions.val[k]
      sp_pcs sp_bases.val[k] (alloc.vec.Vec.deref any) (alloc.vec.Vec.deref needed) = ok true ∧
    prog.functions.val[k].frame_size.val ≤ 65535 ∧
    ∃ c : encode.CompiledFunc, out.funcs.val[k]? = some c ∧ c.arity = prog.functions.val[k].arity

/-- `meta::check` accepting: the StackMap rows are strictly increasing, and `expect_rows` accepted
every function with its base `sp_bases[k]` (`ExpectOk`). -/
theorem meta_check_rows (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize) (e : encode.verify.Entries)
    (h : encode.verify.meta.check prog out a b e = ok (.Ok ())) :
    Increasing out.stack_maps.val ∧ ∀ k < prog.functions.val.length, ExpectOk prog out a b k := by
  unfold encode.verify.meta.check at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm, ln, runOk, s, s1⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  cases runOk
  · exfalso
    cases Result.ok_injective h
  have hall : ∀ k < prog.functions.val.length, ExpectOk prog out a b k := by
    unfold encode.verify.meta.check_loop at hloop
    refine loop_ind _
      (fun (z : alloc.vec.Vec encode.verify.meta.SmRow × alloc.vec.Vec encode.verify.meta.LnRow ×
          Bool × Str × String × Std.Usize) => prog.functions.val.length + 1 - z.2.2.2.2.2.val)
      (fun z => z.2.2.1 = true → ∀ k < z.2.2.2.2.2.val, ExpectOk prog out a b k)
      (fun (y : alloc.vec.Vec encode.verify.meta.SmRow × alloc.vec.Vec encode.verify.meta.LnRow ×
          Bool × Str × String) => y.2.2.1 = true → ∀ k < prog.functions.val.length, ExpectOk prog out a b k)
      ?_ _ _ ?_ hloop rfl
    · rintro ⟨sm0, ln0, r0, s0, s10, fi⟩ hinv
      dsimp only at hinv
      simp only [encode.verify.meta.check_loop.body]
      have hvl : (alloc.vec.Vec.len prog.functions).val = prog.functions.val.length := by
        simp [alloc.vec.Vec.len]
      constructor
      · intro y hy
        by_cases hlt : fi < alloc.vec.Vec.len prog.functions
        · simp only [hlt, ↓reduceIte] at hy
          cases r0
          · simp only [Bool.false_eq_true, ↓reduceIte] at hy
            have hy' := Result.ok_injective hy
            simp only [done.injEq] at hy'
            subst hy'
            intro hc; cases hc
          · simp only [↓reduceIte] at hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            cases Result.ok_injective hy
        · simp only [hlt, ↓reduceIte] at hy
          have hy' := Result.ok_injective hy
          simp only [done.injEq] at hy'
          subst hy'
          have : ¬ fi.val < (alloc.vec.Vec.len prog.functions).val := hlt
          intro hc k hk
          exact hinv hc k (by omega)
      · intro x' hx
        by_cases hlt : fi < alloc.vec.Vec.len prog.functions
        · simp only [hlt, ↓reduceIte] at hx
          have hltv : fi.val < prog.functions.val.length := by
            have : fi.val < (alloc.vec.Vec.len prog.functions).val := hlt; omega
          cases r0
          · simp only [Bool.false_eq_true, ↓reduceIte] at hx
            cases Result.ok_injective hx
          simp only [↓reduceIte] at hx
          obtain ⟨i, hi, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨hil, hiv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hi
          obtain ⟨⟨r, sm1, ln1⟩, hr, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨⟨r1, s2, s3⟩, hm, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have hfi1v := add1_ok _ _ hfi1
          have hx' := Result.ok_injective hx
          simp only [cont.injEq] at hx'
          subst hx'
          dsimp only
          refine ⟨?_, by omega⟩
          intro hc k hk
          cases r with
          | Err ce =>
            have := Result.ok_injective hm
            simp only [Prod.mk.injEq] at this
            have h1 := this.1; subst h1; cases hc
          | Ok u =>
            have := Result.ok_injective hm
            simp only [Prod.mk.injEq] at this
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < fi.val + 1 by omega) with h' | h'
            · exact hinv rfl k h'
            · subst h'
              cases u
              obtain ⟨hfl, any, needed, hsr, hk2, hfr⟩ := expect_rows_ok _ out fi a i _ _ _ _ hr
              have harity := expect_rows_arity _ out fi a i _ _ _ _ hr
              obtain ⟨_, c, hc, hca⟩ := harity
              refine ⟨hfl, hil, any, needed, hsr, ?_, hfr, c, hc, hca⟩
              rw [← hiv]; exact hk2
        · simp only [hlt, ↓reduceIte] at hx
          cases Result.ok_injective hx
    · intro _ k hk; simp at hk
  refine ⟨?_, hall⟩
  qok h1 v1
  try dsimp only at h
  obtain ⟨bs, hbs, h⟩ := (bind_eq_ok _ _ _).mp h
  cases bs
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  have := rows_increasing_true _ hbs
  rwa [BeamcProofs.Top.Orch.deref_val_orch] at this


/-- `verify_encoded_layout` accepting with `(reds, steps, rets)`: some `meta::check` accepted, and
`safepoint_rows` gave `rets` with the same safepoint pcs and bases. -/
theorem verify_encoded_layout_rows (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, steps, rets))) :
    ∃ a b e, encode.verify.meta.check prog out a b e = ok (.Ok ()) ∧
      encode.verify.meta.safepoint_rows prog out a b = ok (.Ok rets) := by
  unfold encode.verify.verify_encoded_layout at h
  try dsimp only at h
  unfold encode.verify.verify_encoded_layout_loop at h
  let n := (alloc.vec.Vec.len prog.functions).val
  exact loop_ind _ (fun (z : alloc.vec.Vec encode.verify.PreparedFunc × Std.Usize) => n - z.2.val)
    (fun _ => True)
    (fun r => ∀ x : (alloc.vec.Vec (Std.U32 × Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
        (alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))), r = .Ok x →
      ∃ a b e, encode.verify.meta.check prog out a b e = ok (.Ok ()) ∧
        encode.verify.meta.safepoint_rows prog out a b = ok (.Ok x.2.2))
    (by
      rintro ⟨pre, fi⟩ -
      simp only [encode.verify.verify_encoded_layout_loop.body]
      split
      · rename_i hlt
        constructor
        · intro y hy
          obtain ⟨rr, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨cf, hcf, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp only [residual_err, bind_ok] at hy
            have hy' := Result.ok_injective hy
            simp only [done.injEq] at hy'
            subst hy'
            intro x hx
            cases hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            simp at hy
        · intro x' hx
          refine ⟨trivial, ?_⟩
          obtain ⟨rr, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hx
            obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
            have hx' := Result.ok_injective hx
            simp only [cont.injEq] at hx'
            subst hx'
            have h1 := add1_ok _ _ hfi1
            have hlt' : fi.val < n := hlt
            dsimp only
            omega
      · constructor
        · intro y hy x hx
          subst hx
          try dsimp only at hy
          obtain ⟨rr, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨cf, hcf, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases rr with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hy
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hy
            obtain ⟨chunks1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨r1, hr1, hy⟩ := (bind_eq_ok _ _ _).mp hy
            cases r1 with
            | Err e => cases Result.ok_injective hy
            | Ok t =>
              obtain ⟨t1, t2, t3, t4, t5⟩ := t
              have hy' := Result.ok_injective hy
              simp only [done.injEq, core.result.Result.Ok.injEq] at hy'
              subst hy'
              exact finish_walk_sites_rows prog out w chunks1 _ hr1
        · intro x' hx
          try dsimp only at hx
          obtain ⟨rr, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hx
            obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            obtain ⟨r1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            cases r1 with
            | Err e => cases Result.ok_injective hx
            | Ok t =>
              obtain ⟨t1, t2, t3, t4, t5⟩ := t
              cases Result.ok_injective hx) _ _ trivial h (reds, steps, rets) rfl

/-- **乙 (`EncodedRowsSound`)**: when `verify_encoded_layout` accepts `out` for `prog` and returns
the safepoints `rets` it walked, every function of `prog` meets `P-B2`: a kept safepoint has, at
its return address, the row the runtime's lookup finds, with the function's frame size and exactly
the safepoint's roots; a safepoint not kept has no row there. -/
theorem encodedRowsSound : BeamcProofs.EncodeVerify.EncodedRowsSound := by
  intro prog out w reds steps rets h i g hg
  obtain ⟨a, b, e, hchk, hsr⟩ := verify_encoded_layout_rows prog out w reds steps rets h
  obtain ⟨hinc, hall⟩ := meta_check_rows prog out a b e hchk
  obtain ⟨hlen, hrows⟩ := safepoint_rows_ok prog out a b rets hsr
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hg).1
  have hgv : prog.functions.val[i] = g := (List.getElem?_eq_some_iff.mp hg).2
  obtain ⟨any, needed, hsr1, hrl, hrowat, hnoclash, -⟩ := hrows i hi (by omega)
  obtain ⟨_, hb, any', needed', hsr2, hkept, hfr, -⟩ := hall i hi
  rw [hsr1] at hsr2
  have hpair := Result.ok_injective hsr2
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  have hrow : BeamcProofs.EncodeVerify.retsRow rets i = rets.val[i].val := by
    unfold BeamcProofs.EncodeVerify.retsRow
    rw [List.getElem?_eq_getElem (by omega)]
  rw [hrow]
  subst hgv
  intro j pc hj hret
  obtain ⟨hbi, hp, ha, hn, he⟩ := hrowat j hj
  have hpc : pc = (a.val[b.val[i].val + j]).val := by
    unfold BeamcProofs.EncodeVerify.retOf at hret
    rw [he] at hret
    simp only [Option.map_some] at hret
    exact (Option.some.inj hret).symm
  have hkeep : BeamcProofs.EncodeVerify.keptOf rets.val[i].val j = ((!any.val[j]) || needed.val[j]) := by
    unfold BeamcProofs.EncodeVerify.keptOf
    rw [he]; simp
  constructor
  · intro hk
    rw [hkeep] at hk
    have hs := kept_rows_ok_sound _ _ _ _ _ _ hkept j hj
      (by simpa using hp) (by simpa [BeamcProofs.Top.Orch.deref_val_orch] using ha)
      (by simpa [BeamcProofs.Top.Orch.deref_val_orch] using hn)
      (by simpa [BeamcProofs.Top.Orch.deref_val_orch] using hk)
    have hinc' : Increasing (alloc.vec.Vec.deref out.stack_maps).val := by
      rw [BeamcProofs.Top.Orch.deref_val_orch]; exact hinc
    obtain ⟨en, hfind, hfr', hroots⟩ := row_at_is_true _ _ _ _ hinc' hs
    refine ⟨en, ?_, ?_, ?_⟩
    · unfold BeamcProofs.EncodeVerify.stackMapOf
      rw [hpc]
      simpa [BeamcProofs.Top.Orch.deref_val_orch] using hfind
    · rw [hfr']
      have : (UScalar.cast .U16 (prog.functions.val[i]).frame_size).val =
          (prog.functions.val[i]).frame_size.val := by
        have h16 : (2 : Nat) ^ UScalarTy.U16.numBits = 65536 := by
          first | rfl | simp [UScalarTy.numBits] | decide
        simp only [UScalar.cast_val_eq, h16]; omega
      exact this
    · rw [hroots, BeamcProofs.Top.Orch.deref_val_orch]
  · intro hk
    rw [hkeep] at hk
    have := hnoclash j hj _ he (by simpa using hk)
    rw [hpc]
    exact has_row_at_false out _ hinc this


/-! ## Calls whose safepoints keep a row (`walked`) -/

/-- `safepoint_refs`: every op whose safepoint needs a StackMap row (`op_safepoint_need` gives
`(sp, true)`: a `CallFunc`, a `CallInd`, a `CallRt` other than `BifCmp`, with a real safepoint)
marks its safepoint `needed`, or the spare slot `n` when `sp` is out of range. -/
theorem safepoint_refs_needed (ops : Slice beamc_core.mach.MachOp) (n : Std.Usize)
    (any needed : alloc.vec.Vec Bool)
    (h : encode.verify.meta.safepoint_refs ops n = ok (any, needed)) :
    ∀ k (hk : k < ops.val.length) (sp : Std.U32),
      encode.verify.meta.op_safepoint_need ops.val[k] = ok (sp, true) →
      needed.val[(if sp.val < n.val then sp.val else n.val)]? = some true := by
  unfold encode.verify.meta.safepoint_refs at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1v := add1_ok _ _ hn1
  obtain ⟨a0, ha0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨d0, hd0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hlen0 : ∀ (v : alloc.vec.Vec Bool),
      alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) n1 false = ok v →
      v.val.length = n.val + 1 := by
    intro v hv
    have sp := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) n1 false rfl
    rw [hv, Aeneas.Std.WP.spec_ok] at sp
    rw [sp]; simp [alloc.vec.Vec.new, List.resize, hn1v]
  unfold encode.verify.meta.safepoint_refs_loop at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Bool × alloc.vec.Vec Bool × Std.Usize) => ops.val.length + 1 - z.2.2.val)
    (fun z => z.1.val.length = n.val + 1 ∧ z.2.1.val.length = n.val + 1 ∧ z.2.2.val ≤ ops.val.length ∧
      ∀ k (hk : k < ops.val.length) (sp : Std.U32), k < z.2.2.val →
        encode.verify.meta.op_safepoint_need ops.val[k] = ok (sp, true) →
        z.2.1.val[(if sp.val < n.val then sp.val else n.val)]? = some true)
    (fun (y : alloc.vec.Vec Bool × alloc.vec.Vec Bool) => ∀ k (hk : k < ops.val.length) (sp : Std.U32),
      encode.verify.meta.op_safepoint_need ops.val[k] = ok (sp, true) →
      y.2.val[(if sp.val < n.val then sp.val else n.val)]? = some true)
    ?_ (a0, d0, 0#usize) (any, needed) ⟨hlen0 _ ha0, hlen0 _ hd0, by simp, fun k _ _ hk => by simp at hk⟩ h
  rintro ⟨a, d, i⟩ ⟨hal, hdl, hle, hinv⟩
  dsimp only at hal hdl hle hinv
  simp only [encode.verify.meta.safepoint_refs_loop.body]
  by_cases hlt : i < Slice.len ops
  · have hltv : i.val < ops.val.length := by simpa [Slice.len] using hlt
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · intro x' hx
      obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hmov⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hmo
      obtain ⟨⟨spi, need⟩, hneed, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi2v : i2.val = spi.val := by
        rw [← cast_val spi]; exact congrArg UScalar.val (Result.ok_injective hi2).symm
      have hi3v : i3.val = spi.val := by
        rw [← cast_val spi]; exact congrArg UScalar.val (Result.ok_injective hi3).symm
      obtain ⟨idx, hidx, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hidxv : idx = (if i2 < n then i3 else n) := by
        unfold encode.verify.meta.sel_usize at hidx
        split at hidx <;> rename_i hc <;> simp_all [Result.ok_injective hidx]
      obtain ⟨⟨_, back⟩, hback, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hbk, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback
      obtain ⟨cur, hcur, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hcl, hcurv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hcur
      obtain ⟨⟨_, back1⟩, hback1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hbk1, hset1⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback1
      obtain ⟨i4, hi4, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi4v := add1_ok _ _ hi4
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by rw [hset]; simp [hal], by rw [hset1]; simp [hdl], by omega, ?_⟩, by omega⟩
      intro k hk sp hki hneedk
      rw [hset1]
      by_cases hspi : (if sp.val < n.val then sp.val else n.val) = idx.val
      · rw [← hspi, List.getElem?_set_self (by rw [← hspi] at hbk1; exact hbk1)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < i.val + 1 by omega) with hk' | hk'
        · have := hinv k hk sp hk' hneedk
          rw [hspi, List.getElem?_eq_getElem hcl] at this
          have hc : cur = true := by rw [hcurv]; exact Option.some.inj this
          simp [hc]
        · subst hk'
          rw [← hmov] at hneedk
          rw [hneed] at hneedk
          have e := Result.ok_injective hneedk
          simp only [Prod.mk.injEq] at e
          obtain ⟨_, rfl⟩ := e
          simp
      · rw [List.getElem?_set_ne (fun e => hspi e.symm)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < i.val + 1 by omega) with hk' | hk'
        · exact hinv k hk sp hk' hneedk
        · exfalso
          subst hk'
          rw [← hmov, hneed] at hneedk
          have e := Result.ok_injective hneedk
          simp only [Prod.mk.injEq] at e
          obtain ⟨hss, _⟩ := e
          rw [hss] at hi2v hi3v
          apply hspi
          rw [hidxv]
          by_cases hc : sp.val < n.val
          · have : i2 < n := by
              show i2.val < n.val
              omega
            simp [hc, this, hi3v]
          · have : ¬ i2 < n := by
              show ¬ i2.val < n.val
              omega
            simp [hc, this]
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have : ¬ i.val < ops.val.length := by simpa [Slice.len] using hlt
      intro k hk sp hneedk
      exact hinv k hk sp (by omega) hneedk
    · intro x' hx
      cases Result.ok_injective hx

/-- **`walked`** (V3b's `walked` on `SafepointCallAt`, with LV's `rets_at_call` for the
address): when `verify_encoded_layout` accepts and returns the safepoint rows `rets`, every call
whose safepoint needs a row (`op_safepoint_need` gives `(sp, true)`: `CallFunc`, `CallInd`, or a
`CallRt` other than `BifCmp`, with `sp ≠ NO_SAFEPOINT = 2^32-1`) names one of its function's
safepoints, whose return address `pc` has the StackMap row the runtime's lookup finds. -/
theorem walked (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (reds : alloc.vec.Vec (Std.U32 × Std.U32))
    (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, steps, rets)))
    (g : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (hf : prog.functions.val[g]? = some f)
    (k : Nat) (hk : k < f.ops.val.length) (sp : Std.U32)
    (hop : encode.verify.meta.op_safepoint_need f.ops.val[k] = ok (sp, true)) :
    sp.val < f.safepoints.val.length ∧
    ∃ pc, BeamcProofs.EncodeVerify.retOf (BeamcProofs.EncodeVerify.retsRow rets g) sp.val = some pc ∧
      BeamcProofs.EncodeVerify.stackMapOf out pc ≠ none := by
  obtain ⟨a, b, e, hchk, hsr⟩ := verify_encoded_layout_rows prog out w reds steps rets h
  obtain ⟨hlen, hrows⟩ := safepoint_rows_ok prog out a b rets hsr
  have hi : g < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have hgv : prog.functions.val[g] = f := (List.getElem?_eq_some_iff.mp hf).2
  obtain ⟨any, needed, hsr1, hrl, hrowat, -, hstray⟩ := hrows g hi (by omega)
  rw [hgv] at hsr1 hrowat hstray
  have hdo : (alloc.vec.Vec.deref f.ops).val = f.ops.val := BeamcProofs.Top.Orch.deref_val_orch _
  have hneed := safepoint_refs_needed (alloc.vec.Vec.deref f.ops) (alloc.vec.Vec.len f.safepoints) any needed hsr1 k (by rw [hdo]; exact hk) sp (by
    have : (alloc.vec.Vec.deref f.ops).val[k]'(by rw [hdo]; exact hk) = f.ops.val[k] := by
      simp [hdo]
    rw [this]; exact hop)
  have hnl : (alloc.vec.Vec.len f.safepoints).val = f.safepoints.val.length := by
    simp [alloc.vec.Vec.len]
  have hsp : sp.val < f.safepoints.val.length := by
    by_contra hc
    have hc' : ¬ sp.val < (alloc.vec.Vec.len f.safepoints).val := by rw [hnl]; exact hc
    rw [if_neg hc', hnl, hstray] at hneed
    cases hneed
  have hc' : sp.val < (alloc.vec.Vec.len f.safepoints).val := by rw [hnl]; exact hsp
  rw [if_pos hc'] at hneed
  have hrow : BeamcProofs.EncodeVerify.retsRow rets g = rets.val[g].val := by
    unfold BeamcProofs.EncodeVerify.retsRow
    rw [List.getElem?_eq_getElem (by omega)]
  obtain ⟨_, _, _, hn, he⟩ := hrowat sp.val hsp
  obtain ⟨pc, hpc⟩ : ∃ pc, BeamcProofs.EncodeVerify.retOf
      (BeamcProofs.EncodeVerify.retsRow rets g) sp.val = some pc :=
    ⟨_, by rw [hrow]; unfold BeamcProofs.EncodeVerify.retOf; rw [he]; rfl⟩
  refine ⟨hsp, pc, hpc, ?_⟩
  have hP := encodedRowsSound prog out w reds steps rets h g f hf sp.val pc hsp hpc
  have hkept : BeamcProofs.EncodeVerify.keptOf (BeamcProofs.EncodeVerify.retsRow rets g) sp.val = true := by
    rw [hrow]
    unfold BeamcProofs.EncodeVerify.keptOf
    rw [he]
    have hnt : needed.val[sp.val] = true := by
      rw [List.getElem?_eq_getElem hn] at hneed; exact Option.some.inj hneed
    simp [hnt]
  obtain ⟨en, hen, -, -⟩ := hP.1 hkept
  rw [hen]; simp

/-! ## Entry points are not return addresses (`retAddrNotEntry`, `xretNotEntry`, `xretNe`) -/

/-- The image's `beamc_xret` (`CompiledTables.ofProgram`'s `xret`): the offset of the first
`.text` symbol named `beamc_xret`. -/
def xretOf (out : encode.CompiledProgram) : Option Nat :=
  (out.symbols.val.find? fun s =>
    s.name == "beamc_xret" && (match s.section with | .Text => true | _ => false)).map (·.offset.val)

/-- The test `is_xret_sym` applies to a symbol. -/
def XretSym (s : encode.DefinedSymbol) : Bool :=
  s.name == "beamc_xret" && (match s.section with | .Text => true | _ => false)

theorem xret_name (s : String) :
    (beamc_core.utf8Bytes s == (beamc_core.abi.SYM_XRET).val) = (s == "beamc_xret") := by
  have e : (beamc_core.abi.SYM_XRET).val = beamc_core.utf8Bytes "beamc_xret" := by
    unfold beamc_core.abi.SYM_XRET
    first | rfl | decide +kernel
  rw [e]
  by_cases hs : s = "beamc_xret"
  · subst hs; simp
  · have h1 : (beamc_core.utf8Bytes s == beamc_core.utf8Bytes "beamc_xret") = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; exact hs (BeamcProofs.Lift.AtomTable.utf8Bytes_inj h)
    have h2 : (s == "beamc_xret") = false := by simp [hs]
    rw [h1, h2]

theorem is_xret_sym_ok (out : encode.CompiledProgram) (i : Std.Usize) (b : Bool)
    (h : encode.verify.meta.is_xret_sym out i = ok b) :
    ∃ hi : i.val < out.symbols.val.length, b = XretSym out.symbols.val[i.val] := by
  unfold encode.verify.meta.is_xret_sym at h
  obtain ⟨sy, hsy, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, hv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hsy
  refine ⟨hl, ?_⟩
  rw [← hv]
  obtain ⟨bn, hbn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hbn' : bn = (sy.name == "beamc_xret") := by
    unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq at hbn
    rw [← xret_name]
    exact (Result.ok_injective hbn).symm
  unfold XretSym
  rw [← hbn']
  cases bn
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← Result.ok_injective h]; simp
  · simp only [↓reduceIte] at h
    unfold encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq at h
    rw [← Result.ok_injective h]
    cases sy.section <;> simp [read_discriminant, encode.SymSection.read_discriminant] <;> decide

private theorem find_take_succ {α} (p : α → Bool) (l : List α) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).find? p = ((l.take i).find? p).or (if p l[i] then some l[i] else none) := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.find?_append]
  cases (l.take i).find? p <;> simp [List.find?_cons, List.find?_nil] <;> split <;> simp_all

theorem xret_text_offset_ok (out : encode.CompiledProgram) (o : Option Std.U32)
    (h : encode.verify.meta.xret_text_offset out = ok o) :
    o.map (·.val) = xretOf out := by
  unfold encode.verify.meta.xret_text_offset encode.verify.meta.xret_text_offset_loop at h
  have hfin : ∀ (found : Option Std.U32), found = ((out.symbols.val.take out.symbols.val.length).find? XretSym).map (·.offset) →
      found.map (·.val) = xretOf out := by
    intro found hf
    subst hf
    unfold xretOf
    rw [List.take_length, Option.map_map]
    rfl
  refine loop_ind _ (fun (z : Option Std.U32 × Std.Usize) => out.symbols.val.length + 1 - z.2.val)
    (fun z => z.2.val ≤ out.symbols.val.length ∧
      z.1 = ((out.symbols.val.take z.2.val).find? XretSym).map (·.offset))
    (fun (y : Option Std.U32) => y.map (·.val) = xretOf out)
    ?_ (none, 0#usize) o ⟨by simp, by simp⟩ h
  rintro ⟨found, i⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv
  simp only [encode.verify.meta.xret_text_offset_loop.body]
  have hvl : (alloc.vec.Vec.len out.symbols).val = out.symbols.val.length := by
    simp [alloc.vec.Vec.len]
  by_cases hlt : i < alloc.vec.Vec.len out.symbols
  · have hltv : i.val < out.symbols.val.length := by
      have : i.val < (alloc.vec.Vec.len out.symbols).val := hlt; omega
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · intro x' hx
      obtain ⟨f1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi2v := add1_ok _ _ hi2
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hi2v, find_take_succ _ _ _ hltv]
      cases hfd : (out.symbols.val.take i.val).find? XretSym
      · rw [hfd] at hinv
        simp only [Option.map_none] at hinv
        subst hinv
        simp only [core.option.Option.is_none, ↓reduceIte] at hf1
        obtain ⟨b1, hb1, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
        obtain ⟨_, hb1v⟩ := is_xret_sym_ok out i b1 hb1
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf1
          rw [← Result.ok_injective hf1]
          have : XretSym out.symbols.val[i.val] = false := hb1v.symm
          simp [this]
        · simp only [↓reduceIte] at hf1
          obtain ⟨ds, hds, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          obtain ⟨_, hdsv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hds
          rw [← Result.ok_injective hf1, hdsv]
          have : XretSym out.symbols.val[i.val] = true := hb1v.symm
          simp [this]
      · rw [hfd] at hinv
        simp only [Option.map_some] at hinv
        subst hinv
        simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at hf1
        rw [← Result.ok_injective hf1]
        simp
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have : ¬ i.val < (alloc.vec.Vec.len out.symbols).val := hlt
      have hi : i.val = out.symbols.val.length := by omega
      rw [hi] at hinv
      exact hfin _ hinv
    · intro x' hx
      cases Result.ok_injective hx

/-- The first loop of `entry_points_ok`: every x-entry within `.text` (`≤ n`) is marked, and the
verdict stays true only if no x-entry is `x`. -/
theorem entry_points_loop0_ok (v : alloc.vec.Vec encode.CompiledFunc) (n : Std.Usize) (x : Std.U32)
    (entry : alloc.vec.Vec Bool) (ok0 : Bool) (hl : entry.val.length = n.val + 1)
    (entry' : alloc.vec.Vec Bool) (ok1 : Bool)
    (h : encode.verify.meta.entry_points_ok_loop0 v n entry x ok0 0#usize = ok (entry', ok1)) :
    entry'.val.length = n.val + 1 ∧
    (ok1 = true → ok0 = true ∧ ∀ j (hj : j < v.val.length), v.val[j].xentry ≠ x) ∧
    ∀ j (hj : j < v.val.length), v.val[j].xentry.val ≤ n.val → entry'.val[v.val[j].xentry.val]? = some true := by
  unfold encode.verify.meta.entry_points_ok_loop0 at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Bool × Bool × Std.Usize) => v.val.length + 1 - z.2.2.val)
    (fun z => z.1.val.length = n.val + 1 ∧ z.2.2.val ≤ v.val.length ∧
      (z.2.1 = true → ok0 = true ∧ ∀ j (hj : j < v.val.length), j < z.2.2.val → v.val[j].xentry ≠ x) ∧
      ∀ j (hj : j < v.val.length), j < z.2.2.val → v.val[j].xentry.val ≤ n.val →
        z.1.val[v.val[j].xentry.val]? = some true)
    (fun (y : alloc.vec.Vec Bool × Bool) => y.1.val.length = n.val + 1 ∧
      (y.2 = true → ok0 = true ∧ ∀ j (hj : j < v.val.length), v.val[j].xentry ≠ x) ∧
      ∀ j (hj : j < v.val.length), v.val[j].xentry.val ≤ n.val → y.1.val[v.val[j].xentry.val]? = some true)
    ?_ (entry, ok0, 0#usize) (entry', ok1) ⟨hl, by simp, fun hc => ⟨hc, fun j _ hj => by simp at hj⟩,
      fun j _ hj => by simp at hj⟩ h
  rintro ⟨e, c, fi⟩ ⟨hel, hle, hok, hmark⟩
  dsimp only at hel hle hok hmark
  simp only [encode.verify.meta.entry_points_ok_loop0.body]
  have hvl : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  by_cases hlt : fi < alloc.vec.Vec.len v
  · have hltv : fi.val < v.val.length := by
      have : fi.val < (alloc.vec.Vec.len v).val := hlt; omega
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · intro x' hx
      obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hcfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hcf
      obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi1v : i1.val = cf.xentry.val := by
        rw [← cast_val cf.xentry]; exact congrArg UScalar.val (Result.ok_injective hi1).symm
      have hi2v : i2.val = cf.xentry.val := by
        rw [← cast_val cf.xentry]; exact congrArg UScalar.val (Result.ok_injective hi2).symm
      obtain ⟨idx, hidx, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hidxv : idx = (if i1 <= n then i2 else n) := by
        unfold encode.verify.meta.sel_usize at hidx
        split at hidx <;> rename_i hc <;> simp_all [Result.ok_injective hidx]
      obtain ⟨cur, hcur, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hcl, hcurv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hcur
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi3v : i3.val = cf.xentry.val := by
        rw [← cast_val cf.xentry]; exact congrArg UScalar.val (Result.ok_injective hi3).symm
      obtain ⟨⟨_, back⟩, hback, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hbk, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback
      obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hfi1v := add1_ok _ _ hfi1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      have hidxle : idx.val ≤ n.val := by
        rw [hidxv]; split
        · rename_i hc; have : i1.val ≤ n.val := hc; omega
        · exact le_refl _
      refine ⟨⟨by rw [hset]; simp [hel], by omega, ?_, ?_⟩, by omega⟩
      · intro hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        obtain ⟨hc0, hc1⟩ := hc
        obtain ⟨hok0, hokj⟩ := hok hc0
        refine ⟨hok0, fun j hj hjl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < fi.val + 1 by omega) with h' | h'
        · exact hokj j hj h'
        · subst h'
          first | exact hc1 | (rw [← hcfv]; exact hc1) | simpa [hcfv] using hc1
      · intro j hj hjl hjn
        rw [hset]
        have hxe : ∀ j' (hj' : j' < v.val.length), j' = fi.val → v.val[j'].xentry = cf.xentry := by
          intro j' hj' e; subst e; rw [hcfv]
        by_cases hsame : v.val[j].xentry.val = idx.val
        · rw [hsame, List.getElem?_set_self (by rw [hel]; omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < fi.val + 1 by omega) with h' | h'
          · have := hmark j hj h' hjn
            rw [hsame, List.getElem?_eq_getElem hcl] at this
            have hc : cur = true := by rw [hcurv]; exact Option.some.inj this
            simp [hc]
          · have e := hxe j hj h'
            have hle3 : i3 <= n := by
              show i3.val ≤ n.val; rw [hi3v, ← e]; exact hjn
            simp [hle3]
        · rw [List.getElem?_set_ne (fun e => hsame e.symm)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < fi.val + 1 by omega) with h' | h'
          · exact hmark j hj h' hjn
          · exfalso; apply hsame
            have e := hxe j hj h'
            have hle1 : i1 <= n := by
              show i1.val ≤ n.val; rw [hi1v, ← e]; exact hjn
            rw [hidxv]; simp [hle1, hi2v, e]
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have : ¬ fi.val < (alloc.vec.Vec.len v).val := hlt
      refine ⟨hel, fun hc => ?_, fun j hj hjn => hmark j hj (by omega) hjn⟩
      obtain ⟨h0, hj⟩ := hok hc
      exact ⟨h0, fun j hjl => hj j hjl (by omega)⟩
    · intro x' hx
      cases Result.ok_injective hx

/-- The second loop of `entry_points_ok`: the verdict stays true only if every safepoint pc is
within `.text` (`≤ n`) and unmarked. -/
theorem entry_points_loop1_ok (sp_pcs : Slice Std.U32) (n : Std.Usize) (entry : alloc.vec.Vec Bool)
    (hl : entry.val.length = n.val + 1) (ok0 : Bool)
    (h : encode.verify.meta.entry_points_ok_loop1 sp_pcs n entry ok0 0#usize = ok true) :
    ok0 = true ∧ ∀ k (hk : k < sp_pcs.val.length), sp_pcs.val[k].val ≤ n.val ∧
      entry.val[sp_pcs.val[k].val]? = some false := by
  unfold encode.verify.meta.entry_points_ok_loop1 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => sp_pcs.val.length + 1 - z.2.val)
    (fun z => z.2.val ≤ sp_pcs.val.length ∧ (z.1 = true → ok0 = true ∧ ∀ k (hk : k < sp_pcs.val.length),
      k < z.2.val → sp_pcs.val[k].val ≤ n.val ∧ entry.val[sp_pcs.val[k].val]? = some false))
    (fun (y : Bool) => y = true → ok0 = true ∧ ∀ k (hk : k < sp_pcs.val.length),
      sp_pcs.val[k].val ≤ n.val ∧ entry.val[sp_pcs.val[k].val]? = some false)
    ?_ (ok0, 0#usize) true ⟨by simp, fun hc => ⟨hc, fun k _ hk => by simp at hk⟩⟩ h rfl
  rintro ⟨c, k⟩ ⟨hle, hinv⟩
  dsimp only at hle hinv
  simp only [encode.verify.meta.entry_points_ok_loop1.body]
  by_cases hlt : k < Slice.len sp_pcs
  · have hltv : k.val < sp_pcs.val.length := by simpa [Slice.len] using hlt
    simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · intro x' hx
      obtain ⟨p1, hp1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hp1v⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hp1
      obtain ⟨pc, hpc, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hpcv : pc.val = p1.val := by
        rw [← cast_val p1]; exact congrArg UScalar.val (Result.ok_injective hpc).symm
      obtain ⟨idx, hidx, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hidxv : idx = (if pc <= n then pc else n) := by
        unfold encode.verify.meta.sel_usize at hidx
        split at hidx <;> rename_i hc <;> simp_all [Result.ok_injective hidx]
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hbl, hbv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hb
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨⟨by omega, fun hc => ?_⟩, by omega⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hc0, hcn, hcb⟩ := hc
      obtain ⟨h0, hk⟩ := hinv hc0
      refine ⟨h0, fun j hj hjk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < k.val + 1 by omega) with h' | h'
      · exact hk j hj h'
      · subst h'
        have hpn : pc.val ≤ n.val := hcn
        have e1 : sp_pcs.val[k.val].val = pc.val := by rw [hpcv, hp1v]
        refine ⟨by omega, ?_⟩
        have hidx' : idx.val = pc.val := by
          have : pc <= n := hcn
          rw [hidxv]; simp [this]
        rw [e1, ← hidx', List.getElem?_eq_getElem hbl, ← hbv, Bool.eq_false_iff.mpr hcb]
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro y hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have : ¬ k.val < sp_pcs.val.length := by simpa [Slice.len] using hlt
      intro hc
      obtain ⟨h0, hk⟩ := hinv hc
      exact ⟨h0, fun j hj => hk j hj (by omega)⟩
    · intro x' hx
      cases Result.ok_injective hx

/-- `entry_points_ok` accepting: `beamc_xret` (`xretOf`) is some `x ≠ 0` that is no function's
x-entry, and every safepoint pc is within `.text` and no function's x-entry. -/
theorem entry_points_ok_true (out : encode.CompiledProgram) (sp_pcs : Slice Std.U32)
    (h : encode.verify.meta.entry_points_ok out sp_pcs = ok true) :
    (∃ x, xretOf out = some x ∧ x ≠ 0 ∧ ∀ f ∈ out.funcs.val, f.xentry.val ≠ x) ∧
    ∀ k (hk : k < sp_pcs.val.length), sp_pcs.val[k].val ≤ out.text.val.length ∧
      ∀ f ∈ out.funcs.val, f.xentry.val ≠ sp_pcs.val[k].val := by
  unfold encode.verify.meta.entry_points_ok at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1v := add1_ok _ _ hn1
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  have he0l : e0.val.length = (alloc.vec.Vec.len out.text).val + 1 := by
    have sp := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) n1 false rfl
    rw [he0, Aeneas.Std.WP.spec_ok] at sp
    rw [sp]; simp [alloc.vec.Vec.new, List.resize, hn1v]
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hov := xret_text_offset_ok out o ho
  obtain ⟨⟨has, x⟩, hhx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨e1, ok1⟩, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨he1l, hok1, hmark⟩ := entry_points_loop0_ok out.funcs _ x e0 _ he0l e1 ok1 hl0
  obtain ⟨hok1t, hpcs⟩ := entry_points_loop1_ok sp_pcs _ e1 he1l ok1 h
  obtain ⟨hhx0, hfx⟩ := hok1 hok1t
  have htl : (alloc.vec.Vec.len out.text).val = out.text.val.length := by simp [alloc.vec.Vec.len]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hhx0
  obtain ⟨hhas, hx0⟩ := hhx0
  cases o with
  | none =>
    simp only at hhx
    cases Result.ok_injective hhx
    cases hhas
  | some x1 =>
    simp only at hhx
    have e := Result.ok_injective hhx
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, hx1⟩ := e
    rw [← hx1] at hfx hx0
    refine ⟨⟨x1.val, by rw [← hov]; rfl, ?_, ?_⟩, ?_⟩
    · intro h0; apply hx0; exact UScalar.eq_of_val_eq (by simpa using h0)
    · intro f hf hfx'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      exact hfx j hj (UScalar.eq_of_val_eq hfx')
    · intro k hk
      obtain ⟨hkn, hke⟩ := hpcs k hk
      refine ⟨by rw [← htl]; exact hkn, ?_⟩
      intro f hf hfe
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      have := hmark j hj (by rw [hfe]; exact hkn)
      rw [hfe, hke] at this
      cases this

/-- `safepoint_rows` accepting: `entry_points_ok` accepted its safepoint pcs. -/
theorem safepoint_rows_entry (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (sp_pcs : Slice Std.U32) (sp_bases : Slice Std.Usize)
    (rows : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.meta.safepoint_rows prog out sp_pcs sp_bases = ok (core.result.Result.Ok rows)) :
    encode.verify.meta.entry_points_ok out sp_pcs = ok true := by
  unfold encode.verify.meta.safepoint_rows at h
  obtain ⟨⟨rows1, clash⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases clash
  · try simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨be, hbe, h⟩ := (bind_eq_ok _ _ _).mp h
    cases be
    · exfalso
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    · exact hbe
  · exfalso
    try simp only [↓reduceIte] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h

/-- **Entry points are never return addresses** (`retAddrNotEntry`, `xretNotEntry`, `xretNe` of
`ProgOfImage`, on the image's `funcs` / `xret` readings: `out.funcs` x-entries, `xretOf out`): when
`verify_encoded_layout` accepts `out` and returns the safepoint rows `rets`, `beamc_xret` is some
`x ≠ 0` that is no function's x-entry, and every safepoint's return address (`retOf`) is within
`.text` and no function's x-entry (a function without one has x-entry 0, so neither is 0). -/
theorem entry_points (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (reds : alloc.vec.Vec (Std.U32 × Std.U32))
    (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, steps, rets))) :
    (∃ x, xretOf out = some x ∧ x ≠ 0 ∧ ∀ f ∈ out.funcs.val, f.xentry.val ≠ x) ∧
    ∀ g sp pc, BeamcProofs.EncodeVerify.retOf (BeamcProofs.EncodeVerify.retsRow rets g) sp = some pc →
      pc ≤ out.text.val.length ∧ ∀ f ∈ out.funcs.val, f.xentry.val ≠ pc := by
  obtain ⟨a, b, e, hchk, hsr⟩ := verify_encoded_layout_rows prog out w reds steps rets h
  obtain ⟨hx, hpcs⟩ := entry_points_ok_true out a (safepoint_rows_entry prog out a b rets hsr)
  refine ⟨hx, fun g sp pc hpc => ?_⟩
  obtain ⟨hlen, hrows⟩ := safepoint_rows_ok prog out a b rets hsr
  unfold BeamcProofs.EncodeVerify.retOf BeamcProofs.EncodeVerify.retsRow at hpc
  cases hg : rets.val[g]? with
  | none => rw [hg] at hpc; simp at hpc
  | some rg =>
    rw [hg] at hpc
    have hgl : g < rets.val.length := (List.getElem?_eq_some_iff.mp hg).1
    have hgv : rets.val[g] = rg := (List.getElem?_eq_some_iff.mp hg).2
    obtain ⟨any, needed, -, hrl, hrowat, -, -⟩ := hrows g (by omega) hgl
    rw [hgv] at hrl hrowat
    cases hsp : rg.val[sp]? with
    | none => rw [hsp] at hpc; simp at hpc
    | some ent =>
      rw [hsp] at hpc
      have hspl : sp < rg.val.length := (List.getElem?_eq_some_iff.mp hsp).1
      obtain ⟨_, hp, _, _, he⟩ := hrowat sp (by omega)
      rw [hsp] at he
      have e1 := Option.some.inj he
      simp only [Option.map_some, Option.some.injEq] at hpc
      subst e1
      rw [← hpc]
      exact hpcs _ hp


/-! ### Every StackMap row is inside `.text` (V5, for K2's `entryNoRow`)

`check` builds the expected rows `sm` from the safepoint pcs `sp_pcs` (`expect_rows` →
`push_sp_rows`), `check_stack_maps` matches each row of `out.stack_maps` to one of them, and
`entry_points_ok` (run by `safepoint_rows`) bounds every safepoint pc by `.text`'s length. -/

/-- Every expected row's pc is one of the safepoint pcs. -/
def PcsIn (sp_pcs : Slice Std.U32) (sm : alloc.vec.Vec encode.verify.meta.SmRow) : Prop :=
  ∀ r ∈ sm.val, ∃ j, ∃ hj : j < sp_pcs.val.length, r.pc = sp_pcs.val[j]

theorem push_sp_rows_pcs (f : BeamcCore.Mach.mach.PhysMachFunction) (si : Std.Usize) (pc : Std.U32)
    (keep : Bool) (sm sm' : alloc.vec.Vec encode.verify.meta.SmRow)
    (ln ln' : alloc.vec.Vec encode.verify.meta.LnRow) (sp_pcs : Slice Std.U32)
    (hpc : ∃ j, ∃ hj : j < sp_pcs.val.length, pc = sp_pcs.val[j]) (hsm : PcsIn sp_pcs sm)
    (h : encode.verify.meta.push_sp_rows f si pc keep sm ln = ok (sm', ln')) :
    PcsIn sp_pcs sm' := by
  unfold encode.verify.meta.push_sp_rows at h
  split at h
  · try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨sm1, hsm1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.1]
    have hp := BeamcProofs.Top.Orch.push_ok _ _ _ hsm1
    intro r hr
    rw [hp] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hsm r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact hpc
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.1]
    exact hsm

theorem expect_rows_loop_pcs (sp_pcs : Slice Std.U32) (sp_base : Std.Usize)
    {fi i i1 i2 i3 i4 i5 i6 i7 v v1 fraw ras v3 any needed}
    (v2 : alloc.vec.Vec _)
    (sm sm' : alloc.vec.Vec encode.verify.meta.SmRow) (ln ln' : alloc.vec.Vec encode.verify.meta.LnRow)
    (ok1 ok1' : Bool) (si : Std.Usize) (hsm : PcsIn sp_pcs sm)
    (h : encode.verify.meta.expect_rows_loop sp_pcs sp_base sm ln fi i i1 i2 i3 i4 i5 i6 i7 v v1 v2
      fraw ras v3 any needed ok1 si = ok (sm', ln', ok1')) :
    PcsIn sp_pcs sm' := by
  unfold encode.verify.meta.expect_rows_loop at h
  refine loop_ind _
    (fun (z : alloc.vec.Vec encode.verify.meta.SmRow × alloc.vec.Vec encode.verify.meta.LnRow ×
        Bool × Std.Usize) => v2.val.length + 1 - z.2.2.2.val)
    (fun z => PcsIn sp_pcs z.1)
    (fun (y : alloc.vec.Vec encode.verify.meta.SmRow × alloc.vec.Vec encode.verify.meta.LnRow ×
        Bool) => PcsIn sp_pcs y.1)
    ?_ _ _ hsm h
  rintro ⟨sm0, ln0, o0, si0⟩ hinv
  dsimp only at hinv
  simp only [encode.verify.meta.expect_rows_loop.body]
  have hvl : (alloc.vec.Vec.len v2).val = v2.val.length := by
    simp [alloc.vec.Vec.len]
  constructor
  · intro y hy
    by_cases hlt : si0 < alloc.vec.Vec.len v2
    · simp only [hlt, ↓reduceIte] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · simp only [hlt, ↓reduceIte] at hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact hinv
  · intro x' hx
    by_cases hlt : si0 < alloc.vec.Vec.len v2
    · simp only [hlt, ↓reduceIte] at hx
      obtain ⟨i9, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨pc, hpc, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨⟨sm1, ln1⟩, hp, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨si1, hsi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hsi := add1_ok _ _ hsi1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      obtain ⟨hj, hpv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hpc
      refine ⟨push_sp_rows_pcs _ _ _ _ _ _ _ _ sp_pcs ⟨_, hj, hpv⟩ hinv hp, ?_⟩
      dsimp only
      have : si0.val < (alloc.vec.Vec.len v2).val := hlt
      omega
    · simp only [hlt, ↓reduceIte] at hx
      cases Result.ok_injective hx

theorem expect_rows_pcs (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (fi : Std.Usize) (sp_pcs : Slice Std.U32) (sp_base : Std.Usize)
    (sm sm' : alloc.vec.Vec encode.verify.meta.SmRow) (ln ln' : alloc.vec.Vec encode.verify.meta.LnRow)
    (r : core.result.Result Unit BeamcCore.Opt.CompileError) (hsm : PcsIn sp_pcs sm)
    (h : encode.verify.meta.expect_rows prog out fi sp_pcs sp_base sm ln = ok (r, sm', ln')) :
    PcsIn sp_pcs sm' := by
  unfold encode.verify.meta.expect_rows at h
  obtain ⟨f, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.1]; exact hsm
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.1]; exact hsm
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.1]; exact hsm
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.1]; exact hsm
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨any, needed⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rows_ok, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm1, ln2, ok1⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  have hl := expect_rows_loop_pcs _ _ _ _ _ _ _ _ _ _ hsm hloop
  try dsimp only at h
  have key : sm' = sm1 := by
    cases ok1 <;> cases rows_ok <;> (try simp only [Bool.false_eq_true, ↓reduceIte] at h) <;>
      (try split at h) <;> (try split at h) <;>
      first
        | (have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm)
        | (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
           have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm)
  rw [key]; exact hl

theorem check_loop_pcs (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize)
    (sm : alloc.vec.Vec encode.verify.meta.SmRow) (ln : alloc.vec.Vec encode.verify.meta.LnRow)
    (runOk : Bool) (s : Str) (s1 : String) (run_err : BeamcCore.Opt.CompileError)
    (h : encode.verify.meta.check_loop prog.atom_table prog.functions prog.exports
      prog.literals prog.on_load prog.records out a b (alloc.vec.Vec.len prog.functions)
      (alloc.vec.Vec.new encode.verify.meta.SmRow) (alloc.vec.Vec.new encode.verify.meta.LnRow)
      true run_err.stage run_err.message 0#usize = ok (sm, ln, runOk, s, s1)) :
    PcsIn a sm := by
  unfold encode.verify.meta.check_loop at h
  refine loop_ind _
    (fun (z : alloc.vec.Vec encode.verify.meta.SmRow × alloc.vec.Vec encode.verify.meta.LnRow ×
        Bool × Str × String × Std.Usize) => prog.functions.val.length + 1 - z.2.2.2.2.2.val)
    (fun z => PcsIn a z.1)
    (fun (y : alloc.vec.Vec encode.verify.meta.SmRow × alloc.vec.Vec encode.verify.meta.LnRow ×
        Bool × Str × String) => PcsIn a y.1)
    ?_ _ _ ?_ h
  · rintro ⟨sm0, ln0, r0, s0, s10, fi⟩ hinv
    dsimp only at hinv
    simp only [encode.verify.meta.check_loop.body]
    have hvl : (alloc.vec.Vec.len prog.functions).val = prog.functions.val.length := by
      simp [alloc.vec.Vec.len]
    constructor
    · intro y hy
      by_cases hlt : fi < alloc.vec.Vec.len prog.functions
      · simp only [hlt, ↓reduceIte] at hy
        cases r0
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy
          have hy' := Result.ok_injective hy
          simp only [done.injEq] at hy'
          subst hy'
          exact hinv
        · simp only [↓reduceIte] at hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases Result.ok_injective hy
      · simp only [hlt, ↓reduceIte] at hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        exact hinv
    · intro x' hx
      by_cases hlt : fi < alloc.vec.Vec.len prog.functions
      · simp only [hlt, ↓reduceIte] at hx
        cases r0
        · simp only [Bool.false_eq_true, ↓reduceIte] at hx
          cases Result.ok_injective hx
        simp only [↓reduceIte] at hx
        obtain ⟨i, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨r, sm1, ln1⟩, hr, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨r1, s2, s3⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hfi1v := add1_ok _ _ hfi1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        dsimp only
        refine ⟨expect_rows_pcs _ out fi a i _ _ _ _ r hinv hr, ?_⟩
        have : fi.val < (alloc.vec.Vec.len prog.functions).val := hlt
        omega
      · simp only [hlt, ↓reduceIte] at hx
        cases Result.ok_injective hx
  · intro r hr
    simp [alloc.vec.Vec.new] at hr

theorem sm_row_ok_pc (out : encode.CompiledProgram) (sm got : Slice encode.verify.meta.SmRow)
    (wi k : Std.Usize) (h : encode.verify.meta.sm_row_ok out sm got wi k = ok true) :
    ∃ (hw : wi.val < sm.val.length) (hk : k.val < out.stack_maps.val.length),
      out.stack_maps.val[k.val].pc_offset = sm.val[wi.val].pc := by
  unfold encode.verify.meta.sm_row_ok at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sr2, hsr2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sme, hsme, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have hb := Result.ok_injective h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hw, hwv⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hsr2
  obtain ⟨hk, hkv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hsme
  refine ⟨hw, hk, ?_⟩
  rw [← hwv, ← hkv]
  exact hb.1.1.1.2

/-- `check_stack_maps` accepting: every row of `out.stack_maps` has the pc of an expected row. -/
theorem check_stack_maps_pcs (out : encode.CompiledProgram) (sm : Slice encode.verify.meta.SmRow)
    (u : Unit) (h : encode.verify.meta.check_stack_maps out sm = ok (.Ok u)) :
    ∀ k (hk : k < out.stack_maps.val.length), ∃ r ∈ sm.val, r.pc = out.stack_maps.val[k].pc_offset := by
  unfold encode.verify.meta.check_stack_maps at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨order, -, h⟩ := (bind_eq_ok _ _ _).mp h
  qok hrows val
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hne
  have hlen : out.stack_maps.val.length = sm.val.length := by
    first
      | simpa using hne
      | simpa [alloc.vec.Vec.len, Slice.len] using hne
  obtain ⟨ok1, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  unfold encode.verify.meta.check_stack_maps_loop1 at hloop
  have := loop_ind _
    (fun (z : Std.Usize × Bool) => sm.val.length + 1 - z.1.val)
    (fun z => z.2 = true → ∀ k (hk : k < out.stack_maps.val.length), k < z.1.val →
      ∃ r ∈ sm.val, r.pc = out.stack_maps.val[k].pc_offset)
    (fun (y : Bool) => y = true → ∀ k (hk : k < out.stack_maps.val.length),
      ∃ r ∈ sm.val, r.pc = out.stack_maps.val[k].pc_offset)
    ?_ _ _ (by intro _ k _ hk0; simp at hk0) hloop
  · exact this rfl
  rintro ⟨k0, o0⟩ hinv
  dsimp only at hinv
  simp only [encode.verify.meta.check_stack_maps_loop1.body]
  have hsl : (Slice.len sm).val = sm.val.length := by simp [Slice.len]
  constructor
  · intro y hy
    by_cases hlt : k0 < Slice.len sm
    · simp only [hlt, ↓reduceIte] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · simp only [hlt, ↓reduceIte] at hy
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro hc k hk
      have : ¬ k0.val < (Slice.len sm).val := hlt
      exact hinv hc k hk (by omega)
  · intro x' hx
    by_cases hlt : k0 < Slice.len sm
    · simp only [hlt, ↓reduceIte] at hx
      have hltv : k0.val < sm.val.length := by
        have : k0.val < (Slice.len sm).val := hlt; omega
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨bb, hbb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨o2, ho2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      dsimp only
      refine ⟨?_, by omega⟩
      intro hc k hk hkk
      cases bb
      · simp only [Bool.false_eq_true, ↓reduceIte] at ho2
        rw [← Result.ok_injective ho2] at hc; cases hc
      simp only [↓reduceIte] at ho2
      have ho := Result.ok_injective ho2
      subst ho
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < k0.val + 1 by omega) with h' | h'
      · exact hinv hc k hk h'
      · subst h'
        obtain ⟨hw, hk', hpc⟩ := sm_row_ok_pc _ _ _ _ _ hbb
        refine ⟨_, List.getElem_mem hw, ?_⟩
        first
          | exact hpc.symm
          | simpa using hpc.symm
    · simp only [hlt, ↓reduceIte] at hx
      cases Result.ok_injective hx

/-- `meta::check` accepting: every row of `out.stack_maps` is at one of the safepoint pcs. -/
theorem meta_check_pcs (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize) (e : encode.verify.Entries)
    (h : encode.verify.meta.check prog out a b e = ok (.Ok ())) :
    ∀ k (hk : k < out.stack_maps.val.length),
      ∃ j, ∃ hj : j < a.val.length, out.stack_maps.val[k].pc_offset = a.val[j] := by
  unfold encode.verify.meta.check at h
  try dsimp only at h
  obtain ⟨run_err, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm, ln, runOk, s, s1⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  have hp := check_loop_pcs prog out a b sm ln runOk s s1 run_err hloop
  cases runOk
  · exfalso
    cases Result.ok_injective h
  qok h1 v1
  intro k hk
  obtain ⟨r, hr, hrpc⟩ := check_stack_maps_pcs out _ v1 h1 k hk
  rw [BeamcProofs.Top.Orch.deref_val_orch] at hr
  obtain ⟨j, hj, hjv⟩ := hp r hr
  exact ⟨j, hj, by rw [← hrpc, hjv]⟩

/-- `verify_encoded_layout` accepting: every StackMap row is at a pc inside `.text` (at most its
length: a return address may be the end of `.text`). -/
theorem stack_maps_in_text (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (reds : alloc.vec.Vec (Std.U32 × Std.U32))
    (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, steps, rets))) :
    ∀ r ∈ out.stack_maps.val, r.pc_offset.val ≤ out.text.val.length := by
  obtain ⟨a, b, e, hchk, hsr⟩ := verify_encoded_layout_rows prog out w reds steps rets h
  obtain ⟨-, hpcs⟩ := entry_points_ok_true out a (safepoint_rows_entry prog out a b rets hsr)
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨j, hj, hjv⟩ := meta_check_pcs prog out a b e hchk k hk
  rw [hjv]
  exact (hpcs j hj).1

/-- The row the runtime's lookup finds at `pc` is inside `.text`: a pc with a row is at most
`.text`'s length. -/
theorem stackMapOf_in_text (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (reds : alloc.vec.Vec (Std.U32 × Std.U32))
    (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok (reds, steps, rets)))
    (pc : Nat) (hs : BeamcProofs.EncodeVerify.stackMapOf out pc ≠ none) :
    pc ≤ out.text.val.length := by
  unfold BeamcProofs.EncodeVerify.stackMapOf at hs
  cases hf : out.stack_maps.val.find? (fun e => e.pc_offset.val == pc) with
  | none => exact absurd hf hs
  | some r =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    rw [← hp]
    exact stack_maps_in_text prog out w reds steps rets h r hm

/-- **The compiled function records have the Mach functions' arities** (`verify_encoded_layout`
accepting: `expect_rows`' `function record differs` passed for every function). -/
theorem layout_arity (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout prog out w = ok (.Ok x)) :
    ∀ (k : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction), prog.functions.val[k]? = some mf →
      ∃ c : encode.CompiledFunc, out.funcs.val[k]? = some c ∧ c.arity = mf.arity := by
  obtain ⟨reds, steps, rets⟩ := x
  obtain ⟨a, b, e, hchk, -⟩ := verify_encoded_layout_rows prog out w reds steps rets h
  obtain ⟨-, hall⟩ := meta_check_rows prog out a b e hchk
  intro k mf hk
  obtain ⟨hkl, hkv⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨_, _, _, _, _, _, _, c, hc, hca⟩ := hall k hkl
  exact ⟨c, hc, by rw [hca]; exact congrArg _ hkv⟩

end BeamcProofs.EncodeVerify.Rows
