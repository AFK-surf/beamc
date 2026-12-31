import BeamcProofs.CertCheck.CheckMachAll
import BeamcProofs.CertCheck.LoopSamples

/-!
# Boot: what an accepted `check_mach_listed` says about the entry cut (rule 12, G7)

`check_mach_listed` refuses a certificate unless

* every cut's invariant has no value facts (its first loop, `CC_FORMAT` otherwise), and
* `find_cut cuts 0` finds an entry cut `e` (tgt position 0) whose src block is `0` and whose
  contract passes `entry_ok` (`CC_ENTRY` otherwise).

`checkMach_entry` reads these off an accepted run: `boot_run`'s `hfacts` for every cut, and the
entry cut with `cutPc = 0`, `cutBlock = 0` and `entry_ok = true` (`hk` through
`BootEntry.entry_ok_spec`). `find_cut` returns its index as a `U32`; with at most `2 ^ 32` cuts
the index is exact (`find_cut_some`).
-/

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 2000000

namespace BeamcProofs.CertCheck.BootAccept

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.Samples (sidx_ok)

/-- **`find_cut`**: a found index (below `2 ^ 32` cuts) is a cut at that tgt position. -/
theorem find_cut_some {cuts : Slice (Std.U32 × Std.U32)} {gb r : Std.U32}
    (hlen : cuts.val.length ≤ 2 ^ 32)
    (h : opt_verify.cut.find_cut cuts gb = ok r) :
    r = opt_verify.cut.NONE ∨ ∃ y, cuts.val[r.val]? = some (gb, y) := by
  unfold opt_verify.cut.find_cut opt_verify.cut.find_cut_loop at h
  refine loop_success _
    (fun x : Std.Usize × Std.Usize × Std.U32 =>
      x.2.2 = opt_verify.cut.NONE ∨ ∃ y, cuts.val[x.2.2.val]? = some (gb, y))
    (fun r => r = opt_verify.cut.NONE ∨ ∃ y, cuts.val[r.val]? = some (gb, y))
    ?_ ?_ _ _ (Or.inl rfl) h
  · rintro ⟨lo, hi, found⟩ ⟨lo', hi', found'⟩ inv step
    unfold opt_verify.cut.find_cut_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · split at step
      · peel_bind step
        peel_bind step
        peel_bind step as mid
        peel_bind step as ⟨i2, x2⟩ with hidx
        obtain ⟨hml, hm⟩ := sidx_ok hidx
        change (if i2 = gb then _ else _) = _ at step
        split at step
        · rename_i heq
          peel_bind step as found1 with hcast
          ok_inj step
          obtain ⟨-, -, e⟩ := step
          subst e
          have hc : UScalar.cast .U32 mid = found1 := Result.ok_injective hcast
          have hv : found1.val = mid.val := by
            rw [← hc]
            simp only [UScalar.cast_val_eq, UScalarTy.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          refine Or.inr ⟨x2, ?_⟩
          rw [hv, List.getElem?_eq_getElem hml, ← hm, heq]
        · split at step
          · peel_bind step
            ok_inj step
            obtain ⟨-, -, e⟩ := step
            subst e
            exact inv
          · ok_inj step
            obtain ⟨-, -, e⟩ := step
            subst e
            exact inv
      · ok_inj step
    · ok_inj step
  · rintro ⟨lo, hi, found⟩ y inv step
    unfold opt_verify.cut.find_cut_loop.body at step
    dsimp only at step inv
    split at step
    · split at step
      · peel_bind step
        peel_bind step
        peel_bind step
        peel_bind step as ⟨i2, x2⟩
        change (if i2 = gb then _ else _) = _ at step
        split at step
        · peel_bind step
          ok_inj step
        · split at step
          · peel_bind step
            ok_inj step
          · ok_inj step
      · ok_inj step
        subst step
        exact inv
    · ok_inj step
      subst step
      exact inv

/-- **`check_mach_listed`'s first loop**: an accepting run (`VALID`) found every cut invariant's
facts empty. -/
theorem loop0_facts {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {fi : BeamcCore.Opt.ssa.FuncId} {m0 f0 : Std.U32} {ar0 : Std.U16} {cc : BeamcCore.Opt.ssa.CallConv}
    {pt rt : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {blocks : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock} {vt : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {segs : Slice opt_verify.seg.Segment}
    {cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt} {abi : certcheck_mach.path_check.Abi}
    {cuts : alloc.vec.Vec (Std.U32 × Std.U32)}
    {inv : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.CutInv} {n : Std.Usize}
    (hn : inv.val.length = n.val)
    (h : certcheck_mach.path_check.check_mach_listed_loop0 ar fi m0 f0 ar0 cc pt rt blocks vt segs cs
      abi cuts inv n 0#usize opt_verify.VALID = ok opt_verify.VALID) :
    ∀ i (hi : i < inv.val.length), (inv.val[i]).facts.val = [] := by
  unfold certcheck_mach.path_check.check_mach_listed_loop0 at h
  have post := loop_success _
    (fun x : Std.Usize × Std.U8 => x.2 = opt_verify.VALID →
      ∀ i (hi : i < x.1.val) (hil : i < inv.val.length), (inv.val[i]).facts.val = [])
    (fun r => r = opt_verify.VALID →
      ∀ i (hi : i < inv.val.length), (inv.val[i]).facts.val = [])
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
        have hiv : i.val < n.val := hlt
        peel_bind step as ⟨i1, i2⟩
        peel_bind step as i7
        -- the per-cut checks: `code1 = VALID` only when this cut's facts are empty
        peel_bind step as code1 with hc1
        peel_bind step as i5 with hi5
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        subst e1 e2
        have hi5v := BeamcProofs.Ssa.add1_ok _ _ hi5
        intro hv j hj hjl
        have nfmt : certcheck.CC_FORMAT ≠ opt_verify.VALID := by
          unfold certcheck.CC_FORMAT opt_verify.VALID; decide
        have tail : ∀ k : Result Std.U8,
            (do
              let ci ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                BeamcCore.Opt.opt_verify.cut.CutInv) inv i
              let b ← alloc.vec.Vec.is_empty ci.facts
              if b then k else ok certcheck.CC_FORMAT) = ok opt_verify.VALID →
            (inv.val[i.val]'(by omega)).facts.val = [] := by
          intro k hk
          obtain ⟨ci, hci, hk⟩ := (bind_eq_ok _ _ _).mp hk
          obtain ⟨b, hemp, hk⟩ := (bind_eq_ok _ _ _).mp hk
          obtain ⟨hcil, hcix⟩ := vidx_ok _ _ _ hci
          by_cases hbt : b = true
          · have hemp' : alloc.vec.Vec.is_empty ci.facts = ok b := hemp
            unfold alloc.vec.Vec.is_empty at hemp'
            have := Result.ok_injective hemp'
            rw [hbt] at this
            subst hcix
            simpa using this
          · rw [if_neg hbt] at hk
            exact absurd (Result.ok_injective hk) nfmt
        have hfi : code1 = opt_verify.VALID → (inv.val[i.val]'(by omega)).facts.val = [] := by
          intro hc
          subst hc
          by_cases hbig : i7 ≥ alloc.vec.Vec.len blocks
          · rw [if_pos hbig] at hc1
            exact absurd (Result.ok_injective hc1) nfmt
          · rw [if_neg hbig] at hc1
            by_cases hpos : i > 0#usize
            · rw [if_pos hpos] at hc1
              peel_bind hc1
              peel_bind hc1 as ⟨i6, x6⟩
              change (if i6 ≥ i1 then _ else _) = _ at hc1
              by_cases hord : i6 ≥ i1
              · rw [if_pos hord] at hc1
                exact absurd (Result.ok_injective hc1) nfmt
              · rw [if_neg hord] at hc1
                exact tail _ hc1
            · rw [if_neg hpos] at hc1
              exact tail _ hc1
        by_cases hjk : j < i.val
        · exact hinv hcode j hjk hjl
        · have : j = i.val := by omega
          subst this
          exact hfi hv
      · rw [if_neg hcode] at step
        ok_inj step
    · rw [if_neg hlt] at step
      ok_inj step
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
      exact hinv hv j (by omega) hj

/-- **The entry cut of an accepted `check_mach_listed`** (`boot_run`'s `hfacts`, `hk`, `hcb`; at most `u32::MAX` cuts, CUTS-U32): every
cut invariant has no facts, and there is an entry cut `e` at tgt position `0` and src block `0`
whose contract passes `entry_ok`. -/
theorem checkMach_entry {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi =
      ok (opt_verify.VALID, ar')) :
    (∀ i (hi : i < cert.cut.inv.val.length), (cert.cut.inv.val[i]).facts.val = []) ∧
    ∃ e, ∃ he : e < cert.cut.cuts.val.length, (cert.cut.cuts.val[e]).1.val = 0 ∧
      (cert.cut.cuts.val[e]).2.val = 0 ∧ ∃ hk : e < cert.contracts.val.length,
      certcheck_mach.path_check.entry_ok f (cert.contracts.val[e]) abi = ok true := by
  unfold certcheck_mach.path_check.check_mach_listed at h
  -- CUTS-U32 (main): more than `u32::MAX` cuts is refused, so the entry index is exact
  peel_bind h as nU with hnU
  peel_bind h as mU with hmU
  by_cases hcu : nU > mU
  · rw [if_pos hcu] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hcu] at h
  have hlen : cert.cut.cuts.val.length ≤ 2 ^ 32 := by
    have hb : cert.cut.cuts.val.length < 2 ^ 64 := by
      have h1 : cert.cut.cuts.val.length ≤ Usize.max := cert.cut.cuts.property
      have h2 : Usize.max < 2 ^ 64 := by
        rcases System.Platform.numBits_eq with h | h <;>
          simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
      omega
    have e1 : nU.val = cert.cut.cuts.val.length := by
      rw [← Result.ok_injective hnU]
      first
      | (simp only [UScalar.cast_val_eq, UScalarTy.numBits]; simp; exact Nat.mod_eq_of_lt hb)
      | (simp [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hb)
      | (simp [UScalar.cast_val_eq]; omega)
    have e2 : mU.val = 2 ^ 32 - 1 := by
      rw [← Result.ok_injective hmU]
      first
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX, U32.rMax])
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX]; rfl)
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX]; decide)
      | (unfold core.num.U32.MAX; simp [UScalar.cast_val_eq])
      | (simp [UScalar.cast_val_eq, core.num.U32.MAX, U32.max])
    have : ¬ mU.val < nU.val := hcu
    omega
  change (if (Slice.len vals != alloc.vec.Vec.len f.val_types) = true then _ else _) = _ at h
  by_cases hc : (Slice.len vals != alloc.vec.Vec.len f.val_types) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (Slice.len segs != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.contracts != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut_rank != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.paths != alloc.vec.Vec.len cert.cut.paths) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  peel_bind h as b
  by_cases hc : b = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  change (if (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true then _ else _) = _ at h
  by_cases hc : (alloc.vec.Vec.len cert.cut.inv != alloc.vec.Vec.len cert.cut.cuts) = true
  · rw [if_pos hc] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc] at h
  have hinvn : cert.cut.inv.val.length = cert.cut.cuts.val.length := by
    have := hc
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    have e := congrArg (fun x : Std.Usize => x.val) this
    simpa using e
  peel_bind h as code with hc0
  by_cases hcv : (code != opt_verify.VALID) = true
  · rw [if_pos hcv] at h; ok_inj h; simp [h.1] at hcv
  rw [if_neg hcv] at h
  have hcode : code = opt_verify.VALID := UScalar.eq_of_val_eq (by simpa using hcv)
  subst hcode
  have hfacts := loop0_facts (n := alloc.vec.Vec.len cert.cut.cuts) (by simpa using hinvn) hc0
  refine ⟨hfacts, ?_⟩
  peel_bind h as entry with hfc
  by_cases hne : entry = ssa_sym.sym.NONE
  · rw [if_pos hne] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hne] at h
  peel_bind h as i8 with hi8
  peel_bind h as ⟨x8, i9⟩ with hidx
  change (if (i9 != 0#u32) = true then _ else _) = _ at h
  by_cases hc9 : (i9 != 0#u32) = true
  · rw [if_pos hc9] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hc9] at h
  peel_bind h as i10 with hi10
  peel_bind h as ce with hce
  peel_bind h as b1 with hb1
  change (if b1 = true then _ else _) = _ at h
  by_cases hcb1 : b1 = true
  swap
  · rw [if_neg hcb1] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  subst hcb1
  -- the entry index
  have hnone : opt_verify.cut.NONE = ssa_sym.sym.NONE := by
    unfold opt_verify.cut.NONE ssa_sym.sym.NONE; rfl
  have hfound := find_cut_some (by simpa using hlen) hfc
  rcases hfound with hn | ⟨y, hy⟩
  · exact absurd (hn.trans hnone) hne
  have h8 : i8.val = entry.val := by
    rw [← Result.ok_injective hi8, BeamcProofs.Ssa.cast_usize]
  have h10 : i10.val = entry.val := by
    rw [← Result.ok_injective hi10, BeamcProofs.Ssa.cast_usize]
  obtain ⟨hl8, hx8⟩ := vidx_ok _ _ _ hidx
  obtain ⟨hl10, hx10⟩ := vidx_ok _ _ _ hce
  have hy' : cert.cut.cuts.val[entry.val]? = some (0#u32, y) := by simpa using hy
  have hlt : entry.val < cert.cut.cuts.val.length := by rw [← h8]; exact hl8
  have hget : cert.cut.cuts.val[entry.val] = (0#u32, y) := by
    rw [List.getElem?_eq_getElem hlt] at hy'; exact Option.some.inj hy'
  have hi9 : i9 = 0#u32 := UScalar.eq_of_val_eq (by simpa using hc9)
  refine ⟨entry.val, hlt, by rw [hget]; simp, ?_, by rw [← h10]; exact hl10, ?_⟩
  · have h8' : cert.cut.cuts.val[entry.val]? = some (x8, i9) := by
      rw [← h8, List.getElem?_eq_getElem hl8, ← hx8]
    rw [hy'] at h8'
    simp only [Option.some.injEq, Prod.mk.injEq] at h8'
    rw [hget]; show y.val = 0; rw [h8'.2, hi9]; simp
  · have e : cert.contracts.val[entry.val]? = some ce := by
      rw [← h10, List.getElem?_eq_getElem hl10, ← hx10]
    rw [List.getElem?_eq_getElem (by rw [← h10]; exact hl10)] at e
    rw [Option.some.inj e]; exact hb1

end BeamcProofs.CertCheck.BootAccept
