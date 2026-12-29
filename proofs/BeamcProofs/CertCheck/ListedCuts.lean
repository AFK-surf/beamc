import BeamcProofs.CertCheck.BootAccept
import BeamcProofs.CertCheck.SegprodGcInline

/-!
# What `check_mach_listed` checks of each cut before any path (WHOLE-STEP's `EdgeStat` and `SegFwd`; LV)

`check_mach_listed`'s first loop looks at every cut `i` once: its block is one of the function's, its label is above
the cut before it, its segment passes `check_segment`, and a contract at block 0 of a cut that is not the entry names
only entry parameters (`label0_ok`), and every contract names values of the function and entry words (`locs_named`,
CUT-CONTRACT-NAMES). `checkMach_cutRow` reads the row off an accepted run; `label0_ok_spec` and `locs_named_spec` say
what the two checks mean. The consumer is `Top/CutFnStat.lean`'s `fnStat_of` (`FnStat.fwd`, `EdgeStat.params`,
`mean`, `typed`).
-/

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 2000000

namespace BeamcProofs.CertCheck.ListedCuts

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-! ## `label0_ok` -/

/-- **`is_entry_param`**: the value is a parameter of block 0. -/
theorem is_entry_param_spec {f : BeamcCore.Opt.ssa.SsaFunction} {u : U32} {b0 : BeamcCore.Opt.ssa.SsaBlock}
    (hb0 : f.blocks.val[0]? = some b0) (h : certcheck_mach.path_check.is_entry_param f u = ok true) :
    ∃ p ∈ b0.params.val, p.val = u.val := by
  unfold certcheck_mach.path_check.is_entry_param at h
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl0, hsb'⟩ := vidx_ok _ _ _ hsb
  have hsb0 : sb = b0 := by
    have e0 : (0#usize : Usize).val = 0 := by simp
    rw [← e0, List.getElem?_eq_getElem hl0] at hb0; cases hb0; exact hsb'
  subst hsb0
  unfold certcheck_mach.path_check.is_entry_param_loop at h
  have post := loop_success _
    (fun x : Bool × Usize => x.1 = true → ∃ p ∈ sb.params.val, p.val = u.val)
    (fun r => r = true → ∃ p ∈ sb.params.val, p.val = u.val)
    ?_ ?_ _ _ (fun hf => by cases hf) h
  · exact post rfl
  · rintro ⟨found, j⟩ ⟨found', j'⟩ inv step
    unfold certcheck_mach.path_check.is_entry_param_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨vi, hvi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨found1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨e1, e2⟩ := step
      subst e1 e2
      obtain ⟨hj, hvi'⟩ := vidx_ok _ _ _ hvi
      intro hf
      split at hf1
      · rename_i heq
        exact ⟨vi, by rw [hvi']; exact List.getElem_mem hj, by rw [heq]⟩
      · have e := Result.ok_injective hf1
        exact inv (by rw [e]; exact hf)
    · ok_inj step
  · rintro ⟨found, j⟩ r inv step
    unfold certcheck_mach.path_check.is_entry_param_loop.body at step
    dsimp only at step inv
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step
      subst step
      exact inv

/-- **`label0_ok`**: every value the contract names is an entry parameter. -/
theorem label0_ok_spec {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    (h : certcheck_mach.path_check.label0_ok f k = ok true) :
    ∀ e ∈ k.mach_locs.val, ∀ lane u, e.2 = .Val lane (.Val u) →
      certcheck_mach.path_check.is_entry_param f u = ok true := by
  unfold certcheck_mach.path_check.label0_ok certcheck_mach.path_check.label0_ok_loop at h
  have post := loop_success _
    (fun x : Bool × Usize => x.1 = true →
      ∀ i (hi : i < x.2.val) (hik : i < k.mach_locs.val.length), ∀ lane u,
        (k.mach_locs.val[i]).2 = .Val lane (.Val u) → certcheck_mach.path_check.is_entry_param f u = ok true)
    (fun r => r = true → ∀ e ∈ k.mach_locs.val, ∀ lane u, e.2 = .Val lane (.Val u) →
      certcheck_mach.path_check.is_entry_param f u = ok true)
    ?_ ?_ _ _ (fun _ i hi => absurd hi (by simp)) h
  · exact post rfl
  · rintro ⟨ok1, i⟩ ⟨ok2, i'⟩ inv step
    unfold certcheck_mach.path_check.label0_ok_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · split at step
      · rename_i hok1
        obtain ⟨⟨l, mng⟩, hlm, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hli, hlm'⟩ := vidx_ok _ _ _ hlm
        try dsimp only at step
        obtain ⟨ok3, h3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        subst e1 e2
        have hi1 := add1_ok _ _ hi2
        intro hok i0 hi hik lane u hm
        rcases Nat.lt_or_ge i0 i.val with lt | ge
        · exact inv hok1 i0 lt hik lane u hm
        · have : i0 = i.val := by omega
          subst this
          rw [show k.mach_locs.val[i.val] = (l, mng) from hlm'.symm] at hm
          have hm : mng = .Val lane (.Val u) := hm
          subst hm
          have h3 : certcheck_mach.path_check.is_entry_param f u = ok ok3 := h3
          rw [h3, hok]
      · ok_inj step
    · ok_inj step
  · rintro ⟨ok1, i⟩ r inv step
    unfold certcheck_mach.path_check.label0_ok_loop.body at step
    dsimp only at step inv
    split at step
    · split at step
      · obtain ⟨⟨l, mng⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        try dsimp only at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
      · rename_i hn
        ok_inj step
        subst step
        exact fun hr => absurd hr hn
    · rename_i hge
      ok_inj step
      subst step
      intro hr e he
      obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem he
      have hge' : ¬ i.val < k.mach_locs.val.length := by
        intro hlt; apply hge; simpa [alloc.vec.Vec.len] using hlt
      exact inv hr i0 (show i0 < i.val by omega) hi0

/-! ## `locs_named` (CUT-CONTRACT-NAMES) -/

/-- **`mean_named`**: a value below `n` other than the unused index `NONE`, or an entry word. -/
theorem mean_named_spec {n : Usize} {m : BeamcCore.Opt.certfmt.LocMeaning}
    (h : certcheck_mach.path_check.mean_named n m = ok true) :
    (∃ lane u, m = .Val lane (.Val u) ∧ u.val < n.val ∧ u ≠ ssa_sym.sym.NONE) ∨
      ∃ reg, m = .EntryWord reg := by
  unfold certcheck_mach.path_check.mean_named at h
  rcases m with ⟨lane, ve⟩ | reg
  · cases ve with
    | Val u =>
      try dsimp only at h
      split at h
      swap
      · exact absurd (show false = true from Result.ok_injective h) (by decide)
      rename_i hne
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      have ei : UScalar.cast .Usize u = i := Result.ok_injective hi
      have hlt : i < n := of_decide_eq_true (Result.ok_injective h)
      have hlt : i.val < n.val := hlt
      rw [← ei, SegprodGcInline.cast_usize_u32] at hlt
      exact .inl ⟨lane, u, rfl, hlt, by simpa [bne_iff_ne] using hne⟩
    | _ => exact absurd (show false = true from Result.ok_injective h) (by decide)
  · exact .inr ⟨reg, rfl⟩

/-- **`locs_named`**: every meaning of the contract is a value of the function or an entry word. -/
theorem locs_named_spec {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    (h : certcheck_mach.path_check.locs_named f k = ok true) :
    ∀ e ∈ k.mach_locs.val, (∃ lane u, e.2 = .Val lane (.Val u) ∧ u.val < f.val_types.val.length ∧
        u ≠ ssa_sym.sym.NONE) ∨
      ∃ reg, e.2 = .EntryWord reg := by
  unfold certcheck_mach.path_check.locs_named at h
  try dsimp only at h
  have hn : (alloc.vec.Vec.len f.val_types).val = f.val_types.val.length := by simp [alloc.vec.Vec.len]
  rw [← hn]
  clear hn
  generalize alloc.vec.Vec.len f.val_types = n at h ⊢
  unfold certcheck_mach.path_check.locs_named_loop at h
  have post := loop_success _
    (fun x : Bool × Usize => x.1 = true →
      ∀ i (hi : i < x.2.val) (hik : i < k.mach_locs.val.length),
        certcheck_mach.path_check.mean_named n (k.mach_locs.val[i]).2 = ok true)
    (fun r => r = true → ∀ e ∈ k.mach_locs.val, certcheck_mach.path_check.mean_named n e.2 = ok true)
    ?_ ?_ _ _ (fun _ i hi => absurd hi (by simp)) h
  · exact fun e he => mean_named_spec (post rfl e he)
  · rintro ⟨ok1, i⟩ ⟨ok2, i'⟩ inv step
    unfold certcheck_mach.path_check.locs_named_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · split at step
      · rename_i hok1
        obtain ⟨⟨l, mng⟩, hlm, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hli, hlm'⟩ := vidx_ok _ _ _ hlm
        try dsimp only at step
        obtain ⟨ok3, h3, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        subst e1 e2
        have hi1 := add1_ok _ _ hi2
        intro hok i0 hi hik
        rcases Nat.lt_or_ge i0 i.val with lt | ge
        · exact inv hok1 i0 lt hik
        · have : i0 = i.val := by omega
          subst this
          rw [show k.mach_locs.val[i.val] = (l, mng) from hlm'.symm]
          show certcheck_mach.path_check.mean_named n mng = ok true
          rw [h3, hok]
      · ok_inj step
    · ok_inj step
  · rintro ⟨ok1, i⟩ r inv step
    unfold certcheck_mach.path_check.locs_named_loop.body at step
    dsimp only at step inv
    split at step
    · split at step
      · obtain ⟨⟨l, mng⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        try dsimp only at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
      · rename_i hn
        ok_inj step
        subst step
        exact fun hr => absurd hr hn
    · rename_i hge
      ok_inj step
      subst step
      intro hr e he
      obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem he
      have hge' : ¬ i.val < k.mach_locs.val.length := by
        intro hlt; apply hge; simpa [alloc.vec.Vec.len] using hlt
      exact inv hr i0 (show i0 < i.val by omega) hi0

/-! ## The loop -/

/-- **The row of cut `i`.** -/
def CutRow (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction)
    (segs : Slice opt_verify.seg.Segment) (cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt)
    (cuts : alloc.vec.Vec (U32 × U32)) (i : Nat) : Prop :=
  ∃ c s k, cuts.val[i]? = some c ∧ segs.val[i]? = some s ∧ cs.val[i]? = some k ∧
    c.2.val < f.blocks.val.length ∧ opt_verify.seg.check_segment ar s = ok true ∧
    (∀ j, j + 1 = i → ∃ c', cuts.val[j]? = some c' ∧ c'.1.val < c.1.val) ∧
    certcheck_mach.path_check.locs_named f k = ok true ∧
    (c.2.val = 0 → c.1.val ≠ 0 → certcheck_mach.path_check.label0_ok f k = ok true)

theorem valid_ne {x : U8} (h : x = certcheck.CC_FORMAT ∨ x = certcheck.CC_STRUCTURE) : x ≠ opt_verify.VALID := by
  rcases h with rfl | rfl
  · unfold certcheck.CC_FORMAT opt_verify.VALID; decide
  · unfold certcheck.CC_STRUCTURE opt_verify.VALID; decide

/-- The checks after the label order: the segment and the contract. -/
theorem tail_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt}
    {abi : certcheck_mach.path_check.Abi}
    {inv : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.CutInv} {i : Usize} {l b : U32} {code : U8}
    (h : (do
      let ci ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        BeamcCore.Opt.opt_verify.cut.CutInv) inv i
      let b1 ← alloc.vec.Vec.is_empty ci.facts
      if b1 then
        let s ← Slice.index_usize segs i
        let b2 ← opt_verify.seg.check_segment ar s
        if b2 then
          let ce ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            BeamcCore.Opt.certfmt.ContractExt) cs i
          let b3 ← certcheck_mach.path_check.locs_sorted ce
          if b3 then
            let bn ← certcheck_mach.path_check.locs_named f ce
            if bn then
              let bs ← certcheck_mach.path_check.locs_in_stack abi ce
              if bs then
                if b = 0#u32 then
                  if l != 0#u32 then
                    let b4 ← certcheck_mach.path_check.label0_ok f ce
                    if b4 then ok code else ok certcheck.CC_FORMAT
                  else ok code
                else ok code
              else ok certcheck.CC_FORMAT
            else ok certcheck.CC_FORMAT
          else ok certcheck.CC_FORMAT
        else ok certcheck.CC_STRUCTURE
      else ok certcheck.CC_FORMAT) = ok opt_verify.VALID) :
    ∃ s k, segs.val[i.val]? = some s ∧ cs.val[i.val]? = some k ∧ opt_verify.seg.check_segment ar s = ok true ∧
      certcheck_mach.path_check.locs_named f k = ok true ∧
      (b.val = 0 → l.val ≠ 0 → certcheck_mach.path_check.label0_ok f k = ok true) := by
  have nf : ∀ {p : Prop}, ok certcheck.CC_FORMAT = ok opt_verify.VALID → p :=
    fun e => absurd (Result.ok_injective e) (valid_ne (.inl rfl))
  have ns : ∀ {p : Prop}, ok certcheck.CC_STRUCTURE = ok opt_verify.VALID → p :=
    fun e => absurd (Result.ok_injective e) (valid_ne (.inr rfl))
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h1 : b1 = true
  swap
  · rw [if_neg h1] at h; exact nf h
  rw [if_pos h1] at h
  obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h2 : b2 = true
  swap
  · rw [if_neg h2] at h; exact ns h
  rw [if_pos h2] at h
  obtain ⟨ce, hce, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h3 : b3 = true
  swap
  · rw [if_neg h3] at h; exact nf h
  rw [if_pos h3] at h
  obtain ⟨bn, hbn, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h5 : bn = true
  swap
  · rw [if_neg h5] at h; exact nf h
  rw [if_pos h5] at h
  obtain ⟨bs, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h6 : bs = true
  swap
  · rw [if_neg h6] at h; exact nf h
  rw [if_pos h6] at h
  obtain ⟨hsl, es⟩ := sidx_ok _ _ _ hs
  obtain ⟨hcl, ec⟩ := vidx_ok _ _ _ hce
  refine ⟨s, ce, by rw [es]; exact List.getElem?_eq_getElem hsl, by rw [ec]; exact List.getElem?_eq_getElem hcl,
    by rw [hb2, h2], by rw [hbn, h5], fun hb hl => ?_⟩
  have hb' : b = 0#u32 := UScalar.eq_of_val_eq (by simpa using hb)
  have hl' : (l != 0#u32) = true := by
    rw [bne_iff_ne]
    intro e
    exact hl (by rw [e]; rfl)
  rw [if_pos hb', if_pos hl'] at h
  obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h4 : b4 = true
  · rw [hb4, h4]
  · rw [if_neg h4] at h; exact nf h

/-- **`check_mach_listed`'s first loop**: an accepting run found every cut's row in order. -/
theorem loop0_cutRow {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt}
    {abi : certcheck_mach.path_check.Abi}
    {cuts : alloc.vec.Vec (U32 × U32)} {inv : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.CutInv} {n : Usize}
    (h : certcheck_mach.path_check.check_mach_listed_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
      f.ret_types f.blocks f.val_types segs cs abi cuts inv n 0#usize opt_verify.VALID = ok opt_verify.VALID) :
    ∀ i, i < n.val → CutRow ar f segs cs cuts i := by
  unfold certcheck_mach.path_check.check_mach_listed_loop0 at h
  have post := loop_success _
    (fun x : Usize × U8 => x.2 = opt_verify.VALID → ∀ i, i < x.1.val → CutRow ar f segs cs cuts i)
    (fun r => r = opt_verify.VALID → ∀ i, i < n.val → CutRow ar f segs cs cuts i)
    ?_ ?_ _ _ (fun _ i hi => absurd hi (by simp)) h
  · exact post rfl
  · rintro ⟨i, code⟩ ⟨i', code'⟩ hinv step
    dsimp only at step hinv ⊢
    unfold certcheck_mach.path_check.check_mach_listed_loop0.body at step
    -- `by_cases`, not `split`: `split`'s `simp` runs out of steps on this body
    by_cases hlt : i < n
    · rw [if_pos hlt] at step
      by_cases hcode : code = opt_verify.VALID
      · rw [if_pos hcode] at step
        peel_bind step as ⟨i1, i2⟩ with hcut
        peel_bind step as i6 with hcast
        peel_bind step as code1 with hc1
        peel_bind step as i5 with hi5
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        subst e1 e2
        have hi5v := add1_ok _ _ hi5
        intro hv j hj
        rcases Nat.lt_or_ge j i.val with lt | ge
        · exact hinv hcode j lt
        obtain rfl : j = i.val := by omega
        subst hv
        have nf : ∀ {p : Prop}, ok certcheck.CC_FORMAT = ok opt_verify.VALID → p :=
          fun e => absurd (Result.ok_injective e) (valid_ne (.inl rfl))
        obtain ⟨hil, ecut⟩ := vidx_ok _ _ _ hcut
        have hcast' : i6 = UScalar.cast .Usize i2 := (Result.ok_injective hcast).symm
        by_cases hbig : i6 ≥ alloc.vec.Vec.len f.blocks
        · rw [if_pos hbig] at hc1; exact nf hc1
        rw [if_neg hbig] at hc1
        have hblk : i2.val < f.blocks.val.length := by
          have h1 : ¬ (alloc.vec.Vec.len f.blocks).val ≤ i6.val := hbig
          rw [hcast', SegprodGcInline.cast_usize_u32] at h1
          simpa [alloc.vec.Vec.len] using h1
        have row : (∀ j, j + 1 = i.val → ∃ c', cuts.val[j]? = some c' ∧ c'.1.val < i1.val) → ∀ s k,
            segs.val[i.val]? = some s ∧ cs.val[i.val]? = some k ∧ opt_verify.seg.check_segment ar s = ok true ∧
              certcheck_mach.path_check.locs_named f k = ok true ∧
              (i2.val = 0 → i1.val ≠ 0 → certcheck_mach.path_check.label0_ok f k = ok true) →
            CutRow ar f segs cs cuts i.val := fun hp s k ht =>
          ⟨(i1, i2), s, k, by rw [ecut]; exact List.getElem?_eq_getElem hil, ht.1, ht.2.1, hblk, ht.2.2.1, hp,
            ht.2.2.2⟩
        by_cases hpos : i > 0#usize
        · rw [if_pos hpos] at hc1
          peel_bind hc1 as i8 with h8
          peel_bind hc1 as ⟨i9, x9⟩ with h9
          change (if i9 ≥ i1 then _ else _) = _ at hc1
          by_cases hord : i9 ≥ i1
          · rw [if_pos hord] at hc1; exact nf hc1
          rw [if_neg hord] at hc1
          obtain ⟨s, k, ht⟩ := tail_ok (f := f) hc1
          obtain ⟨h8l, e9⟩ := vidx_ok _ _ _ h9
          have e8 : i8.val + 1 = i.val := by
            have := UScalar.sub_equiv i 1#usize
            rw [h8] at this
            have hp : (0#usize : Usize).val < i.val := hpos
            simp at this hp
            omega
          refine row (fun j hj => ⟨(i9, x9), ?_, ?_⟩) s k ht
          · obtain rfl : j = i8.val := by omega
            rw [e9]; exact List.getElem?_eq_getElem h8l
          · have h1 : ¬ i1.val ≤ i9.val := hord
            exact Nat.lt_of_not_le h1
        · have hz := hpos
          rw [if_neg hz] at hc1
          obtain ⟨s, k, ht⟩ := tail_ok (f := f) hc1
          refine row (fun j hj => absurd ?_ hz) s k ht
          show (0#usize : Usize).val < i.val
          simp
          omega
      · rw [if_neg hcode] at step; ok_inj step
    · rw [if_neg hlt] at step; ok_inj step
  · rintro ⟨i, code⟩ y hinv step
    dsimp only at step hinv
    unfold certcheck_mach.path_check.check_mach_listed_loop0.body at step
    by_cases hlt : i < n
    · rw [if_pos hlt] at step
      by_cases hcode : code = opt_verify.VALID
      · rw [if_pos hcode] at step
        peel_bind step as ⟨i1, i2⟩
        peel_bind step
        peel_bind step
        peel_bind step
        ok_inj step
      · rw [if_neg hcode] at step
        ok_inj step
        subst step
        intro hv
        exact absurd hv hcode
    · have hge := hlt
      rw [if_neg hlt] at step
      ok_inj step
      subst step
      intro hv j hj
      have hni : n.val ≤ i.val := Nat.le_of_not_lt (fun hl => hge hl)
      exact hinv hv j (by omega)

/-- An accepted run's early refusal is absurd: the refusal's code is not `VALID`. -/
local macro "refused " h:ident : tactic => `(tactic| (
  ok_inj $h
  exact absurd (And.left $h) (by
    first
    | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide)
    | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide)
    | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide))))

/-- **Every cut of an accepted `check_mach_listed` has its row.** -/
theorem checkMach_cutRow {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi =
      ok (opt_verify.VALID, ar')) :
    cert.contracts.val.length = cert.cut.cuts.val.length ∧
      ∀ i, i < cert.cut.cuts.val.length → CutRow ar f segs cert.contracts cert.cut.cuts i := by
  unfold certcheck_mach.path_check.check_mach_listed at h
  -- CUTS-U32 (main): more than `u32::MAX` cuts is refused, so the entry index is exact
  peel_bind h as nU with hnU
  peel_bind h as mU with hmU
  by_cases hcu : nU > mU
  · rw [if_pos hcu] at h; refused h
  rw [if_neg hcu] at h
  change (if (Slice.len vals != alloc.vec.Vec.len f.val_types) = true then _ else _) = _ at h
  by_cases hc : (Slice.len vals != alloc.vec.Vec.len f.val_types) = true
  · rw [if_pos hc] at h; refused h
  rw [if_neg hc] at h
  change (if (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; refused h
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; refused h
  rw [if_neg hc] at h
  have hcn : cert.contracts.val.length = cert.cut.cuts.val.length := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
    simpa using congrArg (fun x : Std.Usize => x.val) hc
  change (if (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; refused h
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true
  · rw [if_pos hc] at h; refused h
  rw [if_neg hc] at h
  peel_bind h as b
  by_cases hc : b = true
  · rw [if_pos hc] at h; refused h
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; refused h
  rw [if_neg hc] at h
  peel_bind h as code with hc0
  by_cases hcv : (code != opt_verify.VALID) = true
  · rw [if_pos hcv] at h; ok_inj h; simp [h.1] at hcv
  rw [if_neg hcv] at h
  have hcode : code = opt_verify.VALID := UScalar.eq_of_val_eq (by simpa using hcv)
  subst hcode
  refine ⟨hcn, fun i hi => ?_⟩
  exact loop0_cutRow (f := f) (abi := abi) (n := alloc.vec.Vec.len cert.cut.cuts) hc0 i (by simpa [alloc.vec.Vec.len] using hi)

/-- The labels of the listed cuts are strictly increasing. -/
theorem cuts_lt {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt}
    {cuts : alloc.vec.Vec (U32 × U32)} (R : ∀ i, i < cuts.val.length → CutRow ar f segs cs cuts i) {i : Nat}
    {a : U32 × U32} (ha : cuts.val[i]? = some a) :
    ∀ {j : Nat} {b : U32 × U32}, i < j → cuts.val[j]? = some b → a.1.val < b.1.val := by
  intro j
  induction j with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro b hij hb
    obtain ⟨c, _, _, hc, -, -, -, -, hp, -⟩ := R (j + 1) (List.getElem?_eq_some_iff.mp hb).1
    rw [hb] at hc
    cases hc
    obtain ⟨c', hc', hlt⟩ := hp j rfl
    rcases Nat.lt_or_ge i j with lt | ge
    · exact Nat.lt_trans (ih lt hc') hlt
    · obtain rfl : i = j := by omega
      rw [ha] at hc'
      cases hc'
      exact hlt

/-- **Only the entry cut has label 0**: a cut with label 0 is the first. -/
theorem cut_zero {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt}
    {cuts : alloc.vec.Vec (U32 × U32)} (R : ∀ i, i < cuts.val.length → CutRow ar f segs cs cuts i) {i : Nat}
    {a : U32 × U32} (ha : cuts.val[i]? = some a) (h0 : a.1.val = 0) : i = 0 := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact h
  · have hl := (List.getElem?_eq_some_iff.mp ha).1
    have h' := cuts_lt R (List.getElem?_eq_getElem (show 0 < cuts.val.length by omega)) h ha
    omega

end BeamcProofs.CertCheck.ListedCuts
