import BeamcProofs.CertCheck.BootAccept

/-!
# An accepted `check_mach_listed` names no location twice in any contract (`locs_sorted`; B3)

`check_mach_listed`'s first loop runs `locs_sorted` on every cut's contract. `checkMach_locsSorted` reads it
off an accepted run (`Top/CutCtxOf.lean` `CutFnData.Accepts.listed`): the premise of
`AliveStart.aliveVal_start`, which `path`'s acceptance alone does not give.
-/

open Aeneas Aeneas.Std Result ControlFlow

set_option maxHeartbeats 2000000

namespace BeamcProofs.CertCheck.LocsSorted

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- **`check_mach_listed`'s first loop**: an accepting run found every contract's locations sorted. -/
theorem loop0_locsSorted {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {fi : BeamcCore.Opt.ssa.FuncId} {m0 f0 : Std.U32} {ar0 : Std.U16} {cc : BeamcCore.Opt.ssa.CallConv}
    {pt rt : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {blocks : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock} {vt : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {segs : Slice opt_verify.seg.Segment}
    {cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt} {abi : certcheck_mach.path_check.Abi}
    {cuts : alloc.vec.Vec (Std.U32 × Std.U32)}
    {inv : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.CutInv} {n : Std.Usize}
    (hn : cs.val.length = n.val)
    (h : certcheck_mach.path_check.check_mach_listed_loop0 ar fi m0 f0 ar0 cc pt rt blocks vt segs cs
      abi cuts inv n 0#usize opt_verify.VALID = ok opt_verify.VALID) :
    ∀ i (hi : i < cs.val.length), certcheck_mach.path_check.locs_sorted cs.val[i] = ok true := by
  unfold certcheck_mach.path_check.check_mach_listed_loop0 at h
  have post := loop_success _
    (fun x : Std.Usize × Std.U8 => x.2 = opt_verify.VALID →
      ∀ i (hi : i < x.1.val) (hil : i < cs.val.length),
        certcheck_mach.path_check.locs_sorted cs.val[i] = ok true)
    (fun r => r = opt_verify.VALID →
      ∀ i (hi : i < cs.val.length), certcheck_mach.path_check.locs_sorted cs.val[i] = ok true)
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
        peel_bind step as code1 with hc1
        peel_bind step as i5 with hi5
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        subst e1 e2
        have hi5v := BeamcProofs.Ssa.add1_ok _ _ hi5
        intro hv j hj hjl
        have nfmt : certcheck.CC_FORMAT ≠ opt_verify.VALID := by
          unfold certcheck.CC_FORMAT opt_verify.VALID; decide
        have nstr : certcheck.CC_STRUCTURE ≠ opt_verify.VALID := by
          unfold certcheck.CC_STRUCTURE opt_verify.VALID; decide
        have tail : ∀ k : BeamcCore.Opt.certfmt.ContractExt → Result Std.U8,
            (do
              let ci ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                BeamcCore.Opt.opt_verify.cut.CutInv) inv i
              let b ← alloc.vec.Vec.is_empty ci.facts
              if b then
                let s ← Slice.index_usize segs i
                let b1 ← opt_verify.seg.check_segment ar s
                if b1 then
                  let ce ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    BeamcCore.Opt.certfmt.ContractExt) cs i
                  let b2 ← certcheck_mach.path_check.locs_sorted ce
                  if b2 then k ce else ok certcheck.CC_FORMAT
                else ok certcheck.CC_STRUCTURE
              else ok certcheck.CC_FORMAT) = ok opt_verify.VALID →
            certcheck_mach.path_check.locs_sorted (cs.val[i.val]'(by omega)) = ok true := by
          intro k hk
          obtain ⟨ci, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
          obtain ⟨b, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
          by_cases hbt : b = true
          · rw [if_pos hbt] at hk
            obtain ⟨s, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
            obtain ⟨b1, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
            by_cases hb1 : b1 = true
            · rw [if_pos hb1] at hk
              obtain ⟨ce, hce, hk⟩ := (bind_eq_ok _ _ _).mp hk
              obtain ⟨b2, hb2, hk⟩ := (bind_eq_ok _ _ _).mp hk
              obtain ⟨hl, he⟩ := vidx_ok _ _ _ hce
              by_cases hbb : b2 = true
              · rw [hbb, he] at hb2; exact hb2
              · rw [if_neg hbb] at hk
                exact absurd (Result.ok_injective hk) nfmt
            · rw [if_neg hb1] at hk
              exact absurd (Result.ok_injective hk) nstr
          · rw [if_neg hbt] at hk
            exact absurd (Result.ok_injective hk) nfmt
        have hfi : code1 = opt_verify.VALID →
            certcheck_mach.path_check.locs_sorted (cs.val[i.val]'(by omega)) = ok true := by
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

/-- **Every contract of an accepted `check_mach_listed` has sorted locations.** -/
theorem checkMach_locsSorted {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi =
      ok (opt_verify.VALID, ar')) :
    ∀ i (hi : i < cert.contracts.val.length),
      certcheck_mach.path_check.locs_sorted cert.contracts.val[i] = ok true := by
  unfold certcheck_mach.path_check.check_mach_listed at h
  -- CUTS-U32 (main): more than `u32::MAX` cuts is refused, so the entry index is exact
  peel_bind h as nU with hnU
  peel_bind h as mU with hmU
  by_cases hcu : nU > mU
  · rw [if_pos hcu] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hcu] at h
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
  have hcn := hc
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
  have hcnl : cert.contracts.val.length = cert.cut.cuts.val.length := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hcn
    simpa using congrArg (fun x : Std.Usize => x.val) hcn
  peel_bind h as code with hc0
  by_cases hcv : (code != opt_verify.VALID) = true
  · rw [if_pos hcv] at h; ok_inj h; simp [h.1] at hcv
  rw [if_neg hcv] at h
  have hcode : code = opt_verify.VALID := UScalar.eq_of_val_eq (by simpa using hcv)
  subst hcode
  exact loop0_locsSorted (n := alloc.vec.Vec.len cert.cut.cuts) (abi := abi) (by simpa using hcnl) hc0

/-- **`locs_in_stack` returning `true` checks every location in `k.mach_locs`.** -/
theorem locs_in_stack_of_mem {abi : certcheck_mach.path_check.Abi}
    {k : BeamcCore.Opt.certfmt.ContractExt}
    (h : certcheck_mach.path_check.locs_in_stack abi k = ok true) :
    ∀ x ∈ k.mach_locs.val, certcheck_mach.path_check.loc_in_stack abi x.1 = ok true := by
  unfold certcheck_mach.path_check.locs_in_stack certcheck_mach.path_check.locs_in_stack_loop at h
  have post := loop_success
    (fun (x : Bool × Std.Usize) => certcheck_mach.path_check.locs_in_stack_loop.body abi k x.1 x.2)
    (fun x : Bool × Std.Usize => x.1 = true →
      ∀ j (hj : j < x.2.val) (hjl : j < k.mach_locs.val.length),
        certcheck_mach.path_check.loc_in_stack abi k.mach_locs.val[j].1 = ok true)
    (fun r => r = true →
      ∀ j (hjl : j < k.mach_locs.val.length),
        certcheck_mach.path_check.loc_in_stack abi k.mach_locs.val[j].1 = ok true)
    ?_ ?_ (true, 0#usize) true (fun _ j hj => absurd hj (by simp)) h
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact post rfl j hj
  · rintro ⟨ok1, i⟩ ⟨ok2, i2⟩ hinv step
    dsimp only at step hinv ⊢
    unfold certcheck_mach.path_check.locs_in_stack_loop.body at step
    by_cases hlt : i < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hlt] at step
      by_cases hok : ok1 = true
      · rw [if_pos hok] at step
        peel_bind step as ⟨ml, mn⟩ with hml
        peel_bind step as ok2' with hok2
        peel_bind step as i2' with hi2
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        subst e1 e2
        have hi2v := BeamcProofs.Ssa.add1_ok _ _ hi2
        obtain ⟨hl, he⟩ := vidx_ok _ _ _ hml
        intro hv j hj hjl
        by_cases hji : j < i.val
        · exact hinv hok j hji hjl
        · have : j = i.val := by omega
          subst this
          have hfst : k.mach_locs.val[i.val].1 = ml := congrArg Prod.fst he
          rw [hfst, ← hv]
          exact hok2
      · rw [if_neg hok] at step
        ok_inj step
    · rw [if_neg hlt] at step
      ok_inj step
  · rintro ⟨ok1, i⟩ r hinv step
    dsimp only at step hinv
    unfold certcheck_mach.path_check.locs_in_stack_loop.body at step
    by_cases hlt : i < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hlt] at step
      by_cases hok : ok1 = true
      · rw [if_pos hok] at step
        peel_bind step as ⟨ml, mn⟩
        peel_bind step
        peel_bind step
        ok_inj step
      · rw [if_neg hok] at step
        ok_inj step
        subst step
        intro hr
        exact absurd hr hok
    · have hge := hlt
      rw [if_neg hlt] at step
      ok_inj step
      subst step
      intro hr j hjl
      have hni : k.mach_locs.val.length ≤ i.val := by
        have := Nat.le_of_not_lt (fun hl => hge hl)
        simpa using this
      exact hinv hr j (by omega) hjl

/-- **`check_mach_listed`'s first loop**: an accepting run checked `locs_in_stack` on every contract. -/
theorem loop0_locsInStack {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {fi : BeamcCore.Opt.ssa.FuncId} {m0 f0 : Std.U32} {ar0 : Std.U16} {cc : BeamcCore.Opt.ssa.CallConv}
    {pt rt : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {blocks : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock} {vt : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {segs : Slice opt_verify.seg.Segment}
    {cs : alloc.vec.Vec BeamcCore.Opt.certfmt.ContractExt} {cuts : alloc.vec.Vec (Std.U32 × Std.U32)}
    {inv : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.CutInv} {n : Std.Usize}
    (hn : cs.val.length = n.val)
    (abi : certcheck_mach.path_check.Abi)
    (h : certcheck_mach.path_check.check_mach_listed_loop0 ar fi m0 f0 ar0 cc pt rt blocks vt segs cs
      abi cuts inv n 0#usize opt_verify.VALID = ok opt_verify.VALID) :
    ∀ i (hi : i < cs.val.length), certcheck_mach.path_check.locs_in_stack abi cs.val[i] = ok true := by
  unfold certcheck_mach.path_check.check_mach_listed_loop0 at h
  have post := loop_success _
    (fun x : Std.Usize × Std.U8 => x.2 = opt_verify.VALID →
      ∀ i (hi : i < x.1.val) (hil : i < cs.val.length),
        certcheck_mach.path_check.locs_in_stack abi cs.val[i] = ok true)
    (fun r => r = opt_verify.VALID →
      ∀ i (hi : i < cs.val.length),
        certcheck_mach.path_check.locs_in_stack abi cs.val[i] = ok true)
    ?_ ?_ _ _ (fun _ i hi => absurd hi (by simp)) h
  · exact post rfl
  · rintro ⟨i, code⟩ ⟨i', code'⟩ hinv step
    dsimp only at step hinv ⊢
    unfold certcheck_mach.path_check.check_mach_listed_loop0.body at step
    by_cases hlt : i < n
    · rw [if_pos hlt] at step
      by_cases hcode : code = opt_verify.VALID
      · rw [if_pos hcode] at step
        have hiv : i.val < n.val := hlt
        peel_bind step as ⟨i1, i2⟩
        peel_bind step as i7
        peel_bind step as code1 with hc1
        peel_bind step as i5 with hi5
        ok_inj step
        obtain ⟨e1, e2⟩ := step
        subst e1 e2
        have hi5v := BeamcProofs.Ssa.add1_ok _ _ hi5
        intro hv j hj hjl
        have nfmt : certcheck.CC_FORMAT ≠ opt_verify.VALID := by
          unfold certcheck.CC_FORMAT opt_verify.VALID; decide
        have nstr : certcheck.CC_STRUCTURE ≠ opt_verify.VALID := by
          unfold certcheck.CC_STRUCTURE opt_verify.VALID; decide
        have tail : (do
              let ci ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                BeamcCore.Opt.opt_verify.cut.CutInv) inv i
              let b ← alloc.vec.Vec.is_empty ci.facts
              if b then
                let s ← Slice.index_usize segs i
                let b1 ← opt_verify.seg.check_segment ar s
                if b1 then
                  let ce ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    BeamcCore.Opt.certfmt.ContractExt) cs i
                  let b2 ← certcheck_mach.path_check.locs_sorted ce
                  if b2 then
                    let b3 ← certcheck_mach.path_check.locs_named
                      { id := fi, mod_atom := m0, fun_atom := f0, arity := ar0, conv := cc,
                        param_types := pt, ret_types := rt, blocks := blocks, val_types := vt } ce
                    if b3 then
                      let b4 ← certcheck_mach.path_check.locs_in_stack abi ce
                      if b4 then
                        if i5 = 0#u32 then
                          if i4 != 0#u32 then
                            let b5 ← certcheck_mach.path_check.label0_ok
                              { id := fi, mod_atom := m0, fun_atom := f0, arity := ar0, conv := cc,
                                param_types := pt, ret_types := rt, blocks := blocks, val_types := vt } ce
                            if b5 then ok opt_verify.VALID else ok certcheck.CC_FORMAT
                          else ok opt_verify.VALID
                        else ok opt_verify.VALID
                      else ok certcheck.CC_FORMAT
                    else ok certcheck.CC_FORMAT
                  else ok certcheck.CC_FORMAT
                else ok certcheck.CC_STRUCTURE
              else ok certcheck.CC_FORMAT) = ok opt_verify.VALID →
            certcheck_mach.path_check.locs_in_stack abi (cs.val[i.val]'(by omega)) = ok true := by
          intro hk
          obtain ⟨ci, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
          obtain ⟨b, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
          by_cases hbt : b = true
          · rw [if_pos hbt] at hk
            obtain ⟨s, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
            obtain ⟨b1, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
            by_cases hb1 : b1 = true
            · rw [if_pos hb1] at hk
              obtain ⟨ce, hce, hk⟩ := (bind_eq_ok _ _ _).mp hk
              obtain ⟨b2, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
              obtain ⟨hl, he⟩ := vidx_ok _ _ _ hce
              by_cases hb2 : b2 = true
              · rw [if_pos hb2] at hk
                obtain ⟨b3, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
                by_cases hb3 : b3 = true
                · rw [if_pos hb3] at hk
                  obtain ⟨b4, hb4, hk⟩ := (bind_eq_ok _ _ _).mp hk
                  by_cases hb4t : b4 = true
                  · rw [hb4t, he] at hb4; exact hb4
                  · rw [if_neg hb4t] at hk
                    exact absurd (Result.ok_injective hk) nfmt
                · rw [if_neg hb3] at hk
                  exact absurd (Result.ok_injective hk) nfmt
              · rw [if_neg hb2] at hk
                exact absurd (Result.ok_injective hk) nfmt
            · rw [if_neg hb1] at hk
              exact absurd (Result.ok_injective hk) nstr
          · rw [if_neg hbt] at hk
            exact absurd (Result.ok_injective hk) nfmt
        have hfi : code1 = opt_verify.VALID →
            certcheck_mach.path_check.locs_in_stack abi (cs.val[i.val]'(by omega)) = ok true := by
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
                exact tail hc1
            · rw [if_neg hpos] at hc1
              exact tail hc1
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

/-- **Every contract of an accepted `check_mach_listed` passes `locs_in_stack`.** -/
theorem checkMach_locsInStack {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {segs : Slice opt_verify.seg.Segment}
    {cert : BeamcCore.Opt.certfmt.Cert} {abi : certcheck_mach.path_check.Abi}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi =
      ok (opt_verify.VALID, ar')) :
    ∀ i (hi : i < cert.contracts.val.length),
      ∀ x ∈ cert.contracts.val[i].mach_locs.val,
        certcheck_mach.path_check.loc_in_stack abi x.1 = ok true := by
  unfold certcheck_mach.path_check.check_mach_listed at h
  peel_bind h as nU with hnU
  peel_bind h as mU with hmU
  by_cases hcu : nU > mU
  · rw [if_pos hcu] at h; (ok_inj h; exact absurd h.1 (by first | (unfold certcheck.CC_FORMAT opt_verify.VALID; decide) | (unfold certcheck.CC_ENTRY opt_verify.VALID; decide) | (unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)))
  rw [if_neg hcu] at h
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
  have hcn := hc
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
  have hcnl : cert.contracts.val.length = cert.cut.cuts.val.length := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hcn
    simpa using congrArg (fun x : Std.Usize => x.val) hcn
  peel_bind h as code with hc0
  by_cases hcv : (code != opt_verify.VALID) = true
  · rw [if_pos hcv] at h; ok_inj h; simp [h.1] at hcv
  rw [if_neg hcv] at h
  have hcode : code = opt_verify.VALID := UScalar.eq_of_val_eq (by simpa using hcv)
  subst hcode
  intro i hi
  exact locs_in_stack_of_mem (loop0_locsInStack (n := alloc.vec.Vec.len cert.cut.cuts) (by simpa using hcnl) abi hc0 i hi)

end BeamcProofs.CertCheck.LocsSorted
