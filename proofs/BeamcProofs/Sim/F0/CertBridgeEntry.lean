import BeamcProofs.Sim.F0.CertBridge

/-!
# The Bridge, entry template: the extracted `entry_cert` accepting implies the mirror accepts

The split of the Bridge (V2 / P2, 12-12): this file reads back `entry_loc_ok`, the two loops of
`entry_body`, `entry_body` and `entry_cert` of `crates/beamc-core/src/mach_verify/cert.rs`
to the mirrors `entryLocOk`, `entryBody`, `entryCert` (`CertCheck.lean`), in the shape of
the leaves (`f args = .ok r → r = mirror (absFx x arch) args'`). `entry_cert_ok` takes the reading
of `probe_ok` (`probeOk`) as a premise.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open Result

variable {x : RFx} {arch : Arch}

/-- `src == Src::Reg(r)`. -/
theorem src_eq_reg_ok {s : RSrc} {r : U8} {c : Bool}
    (h : mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc.eq s (.Reg r) = .ok c) :
    c = decide (srcAbs s = .reg r.val) := by
  cases s <;> simp [mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc.eq,
    mach_verify.cert.Src.read_discriminant, srcAbs, lift, core.cmp.impls.PartialEqU8.eq] at h ⊢
  all_goals first
    | (subst h; rfl)
    | (rw [← h]; simp [UScalar.val_eq_iff_eq] )
    | (subst h; simp)
    | skip
  all_goals (try exact UScalar.eq_equiv _ _)

/-- The entry block of the function. -/
theorem entry_block_ok {sb b0 : ssa.SsaBlock} (h0 : x.f.blocks.val[0]? = some b0)
    (hsb : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) x.f.blocks 0#usize =
      .ok sb) : sb = b0 := by
  obtain ⟨hi, hsb'⟩ := vidx_ok _ _ _ hsb
  have : x.f.blocks.val[0]? = some sb := by rw [hsb']; exact List.getElem?_eq_getElem hi
  exact Option.some.inj (this.symm.trans h0)

theorem cast_u32_usize {n : U32} {i : Usize} (h : lift (UScalar.cast .Usize n) = .ok i) :
    i.val = n.val := by
  have := lift_ok h
  subst this
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := n.hBounds; scalar_tac)

/-- **`entry_loc_ok`**: a located entry parameter is in its argument register after the entry's
moves. -/
theorem entry_loc_ok_ok (ar : ArchRel x.a arch) {b0 : ssa.SsaBlock}
    (h0 : x.f.blocks.val[0]? = some b0) (small : b0.params.val.length < 4294967295)
    {fr k0 : Usize} {e : RLoc} {b : Bool}
    (h : mach_verify.cert.entry_loc_ok x fr k0 e = .ok b) :
    b = entryLocOk (absFx x arch) b0.params.val fr.val k0.val (locAbs e) := by
  unfold mach_verify.cert.entry_loc_ok at h
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := entry_block_ok h0 hsb
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hix := index_of_ok (by simpa using small) hn
  simp only [BeamcProofs.Ssa.deref_val] at hix
  unfold entryLocOk
  simp only [locAbs]
  split at h
  · rename_i hnone
    cases Result.ok_injective h
    rw [← hix, hnone, none_val]
    simp [opt]
  · rename_i hne
    have hne' : n.val ≠ NONE := fun q => hne (UScalar.eq_of_val_eq (by rw [q, none_val]))
    rw [← hix]
    simp only [opt, hne', if_false]
    obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv := cast_u32_usize hi
    obtain ⟨q, hq, h⟩ := (bind_eq_ok _ _ _).mp h
    have hq' := arg_src_ok ar hq
    rw [hiv] at hq'
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    have hc' := src_ne_none_ok hc
    simp only [absFx_arch]
    simp only [← hq']
    simp only [← src_of_vloc_ok hs1, absFx_frame, absFx_save]
    split at h
    · rename_i hct
      rw [hct] at hc'
      have hne : srcAbs q ≠ .none := by simpa using hc'.symm
      obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
      have hsrc := src_ok_ok hsb
      split at h
      · rename_i hok
        obtain ⟨s2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
        have hm := msrc_ok ar hs2
        have he := src_eq_gen_ok h
        rw [he, ← hm, ← hsrc, hok]
        apply Bool.eq_iff_iff.mpr
        simp only [hne, decide_eq_true_eq, Bool.and_eq_true, ne_eq, not_false_eq_true, true_and,
          Bool.true_and, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨fun e => by rw [e], srcAbs_inj⟩
      · rename_i hno
        cases Result.ok_injective h
        rw [← hsrc]
        simp [hno]
    · rename_i hcf
      cases Result.ok_injective h
      have hn : srcAbs q = .none := by
        rw [show c = false by simpa using hcf] at hc'; simpa using hc'.symm
      simp [hn]

/-- `entry_body`'s loop 0 (the entry row's locations), on `x`'s fields. -/
abbrev entryLoop0 (x : RFx) (k0 fr : Usize) (r0 : RRow) (j : Usize) (ok1 : Bool) : Result Bool :=
  mach_verify.cert.entry_body_loop0 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
    x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf x.frame x.save x.label_at
    x.block_row x.cert k0 fr r0 j ok1

theorem entry_loop0_ok (ar : ArchRel x.a arch) {b0 : ssa.SsaBlock}
    (h0 : x.f.blocks.val[0]? = some b0) (small : b0.params.val.length < 4294967295)
    {k0 fr : Usize} {r0 : RRow} :
    ∀ n (j : Usize) (ok1 b : Bool), r0.loc.val.length - j.val = n →
      entryLoop0 x k0 fr r0 j ok1 = .ok b →
      b = (ok1 && (r0.loc.val.drop j.val).all
        (fun e => entryLocOk (absFx x arch) b0.params.val fr.val k0.val (locAbs e))) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 b hn h
    unfold entryLoop0 at h
    rw [mach_verify.cert.entry_body_loop0] at h
    split at h
    · rename_i hj; have : j.val < r0.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega
    · have e := (Result.ok_injective h).symm; subst e
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro j ok1 b hn h
    unfold entryLoop0 at h
    rw [mach_verify.cert.entry_body_loop0] at h
    split at h
    · rename_i hj
      have hj' : j.val < r0.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      obtain ⟨le, hle, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hle'⟩ := vidx_ok _ _ _ hle
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      have hc' : mach_verify.cert.entry_loc_ok x fr k0 le = ok c := hc
      have hcv := entry_loc_ok_ok ar h0 small hc'
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 ok2 b (by omega) h
      rw [r', hj1v, List.drop_eq_getElem_cons hj', List.all_cons, ← hle', ← hcv]
      split at hok2
      · rename_i hcb; have e := (Result.ok_injective hok2).symm; subst e; subst hcb
        simp
      · rename_i hcb; have e := (Result.ok_injective hok2).symm; subst e
        simp at hcb; subst hcb; simp
    · rename_i hj; have : ¬ j.val < r0.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega

/-- `entry_body`'s loop 1 (the entry row's locations), on `x`'s fields. -/
abbrev entryLoop1 (x : RFx) (k0 fr : Usize) (r0 : RRow) (j : Usize) (ok1 : Bool) : Result Bool :=
  mach_verify.cert.entry_body_loop1 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
    x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf x.frame x.save x.label_at
    x.block_row x.cert k0 fr r0 j ok1

theorem entry_loop1_ok (ar : ArchRel x.a arch) {b0 : ssa.SsaBlock}
    (h0 : x.f.blocks.val[0]? = some b0) (small : b0.params.val.length < 4294967295)
    {k0 fr : Usize} {r0 : RRow} :
    ∀ n (j : Usize) (ok1 b : Bool), r0.loc.val.length - j.val = n →
      entryLoop1 x k0 fr r0 j ok1 = .ok b →
      b = (ok1 && (r0.loc.val.drop j.val).all
        (fun e => entryLocOk (absFx x arch) b0.params.val fr.val k0.val (locAbs e))) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 b hn h
    unfold entryLoop1 at h
    rw [mach_verify.cert.entry_body_loop1] at h
    split at h
    · rename_i hj; have : j.val < r0.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega
    · have e := (Result.ok_injective h).symm; subst e
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro j ok1 b hn h
    unfold entryLoop1 at h
    rw [mach_verify.cert.entry_body_loop1] at h
    split at h
    · rename_i hj
      have hj' : j.val < r0.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      obtain ⟨le, hle, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hle'⟩ := vidx_ok _ _ _ hle
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      have hc' : mach_verify.cert.entry_loc_ok x fr k0 le = ok c := hc
      have hcv := entry_loc_ok_ok ar h0 small hc'
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 ok2 b (by omega) h
      rw [r', hj1v, List.drop_eq_getElem_cons hj', List.all_cons, ← hle', ← hcv]
      split at hok2
      · rename_i hcb; have e := (Result.ok_injective hok2).symm; subst e; subst hcb
        simp
      · rename_i hcb; have e := (Result.ok_injective hok2).symm; subst e
        simp at hcb; subst hcb; simp
    · rename_i hj; have : ¬ j.val < r0.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega

theorem entry_loop0_all (ar : ArchRel x.a arch) {b0 : ssa.SsaBlock}
    (h0 : x.f.blocks.val[0]? = some b0) (small : b0.params.val.length < 4294967295)
    {k0 fr : Usize} {r0 : RRow} {b : Bool} (h : entryLoop0 x k0 fr r0 0#usize true = .ok b) :
    b = (rowAbs r0).loc.all (entryLocOk (absFx x arch) b0.params.val fr.val k0.val) := by
  rw [entry_loop0_ok ar h0 small _ _ _ _ rfl h]; simp [rowAbs, List.all_map]; rfl

theorem entry_loop1_all (ar : ArchRel x.a arch) {b0 : ssa.SsaBlock}
    (h0 : x.f.blocks.val[0]? = some b0) (small : b0.params.val.length < 4294967295)
    {k0 fr : Usize} {r0 : RRow} {b : Bool} (h : entryLoop1 x k0 fr r0 0#usize true = .ok b) :
    b = (rowAbs r0).loc.all (entryLocOk (absFx x arch) b0.params.val fr.val k0.val) := by
  rw [entry_loop1_ok ar h0 small _ _ _ _ rfl h]; simp [rowAbs, List.all_map]; rfl

/-- The part of `entry_body` after `from` (`p`) is known: the mirror's `match` on `some p`. -/
theorem entry_tail (p k : Nat) (fx : Fx) :
    (match some p, fx.f.blocks.val[0]?, fx.row 0 with
      | some p, some b0, some r0 =>
        decide (p ≤ k) && fx.movesOk p k && nodupB b0.params.val &&
          r0.loc.all (entryLocOk fx b0.params.val p k)
      | _, _, _ => false) =
    (decide (p ≤ k) && match fx.f.blocks.val[0]?, fx.row 0 with
      | some b0, some r0 => fx.movesOk p k && nodupB b0.params.val &&
          r0.loc.all (entryLocOk fx b0.params.val p k)
      | _, _ => false) := by
  rcases fx.f.blocks.val[0]? with _ | b0 <;> rcases fx.row 0 with _ | r0 <;> simp [Bool.and_assoc]

/-- **`entry_body`**. `small`: the entry block's parameters fit a `u32` index below `NONE`. -/
theorem entry_body_ok (ar : ArchRel x.a arch)
    (small : ∀ b0 : ssa.SsaBlock, x.f.blocks.val[0]? = some b0 → b0.params.val.length < 4294967295)
    {q : Usize} {b : Bool} (h : mach_verify.cert.entry_body x q = .ok b) :
    b = entryBody (absFx x arch) q.val := by
  unfold mach_verify.cert.entry_body at h
  obtain ⟨k0, hk0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hk0v : k0.val = (absFx x arch).opAtR 0 := op_at_ok hk0
  unfold entryBody
  rw [← hk0v]
  split at h
  · rename_i hn; cases Result.ok_injective h; rw [hn, none_val]; simp
  rename_i hn
  have hn' : k0.val ≠ NONE := fun q => hn (UScalar.eq_of_val_eq (by rw [q, none_val]))
  simp only [ne_eq, hn', not_false_eq_true, decide_true, Bool.true_and]
  obtain ⟨k01, hk01, h⟩ := (bind_eq_ok _ _ _).mp h
  have hk01v := cast_u32_usize hk01
  rw [← hk01v]
  -- the common tail, once `from` is `p`
  have tail : ∀ (p : Usize) (L : RRow → Result Bool),
      (∀ r0 c, L r0 = .ok c → ∀ b0, x.f.blocks.val[0]? = some b0 →
        c = (rowAbs r0).loc.all (entryLocOk (absFx x arch) b0.params.val p.val k01.val)) →
      (do
        if k01 < p then ok false
        else
          let b ← mach_verify.cert.Fx.moves_ok x p k01
          if b then
            let sb ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
              x.f.blocks 0#usize
            let i1 ← lift (UScalar.cast .Usize mach_verify.cert.NONE)
            if alloc.vec.Vec.len sb.params ≥ i1 then ok false
            else
              let s := alloc.vec.Vec.deref sb.params
              let b1 ← mach_verify.cert.nodup s
              if b1 then
                let o ← mach_verify.cert.Fx.row x 0#usize
                match o with
                | none => ok false
                | some r => L r
              else ok false
          else ok false : Result Bool) = .ok b →
      b = (match some p.val, (absFx x arch).f.blocks.val[0]?, (absFx x arch).row 0 with
        | some p, some b0, some r0 =>
          decide (p ≤ k01.val) && (absFx x arch).movesOk p k01.val && nodupB b0.params.val &&
            r0.loc.all (entryLocOk (absFx x arch) b0.params.val p k01.val)
        | _, _, _ => false) := by
    intro p L hL h
    rw [entry_tail]
    split at h
    · rename_i hlt
      cases Result.ok_injective h
      have : ¬ p.val ≤ k01.val := by
        have := (UScalar.lt_equiv _ _).mp hlt; omega
      simp [this]
    rename_i hlt
    have hle : p.val ≤ k01.val := by
      have : ¬ k01.val < p.val := fun q => hlt ((UScalar.lt_equiv _ _).mpr q)
      omega
    simp only [hle, decide_true, Bool.true_and]
    obtain ⟨mv, hmv, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmvv := moves_ok_ok ar hmv
    split at h
    · rename_i hm
      obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hi, hsb'⟩ := vidx_ok _ _ _ hsb
      have hb0 : x.f.blocks.val[0]? = some sb := by
        rw [hsb']; exact List.getElem?_eq_getElem hi
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi1v := lift_ok hi1
      subst hi1v
      by_cases hbig : alloc.vec.Vec.len sb.params ≥ UScalar.cast .Usize mach_verify.cert.NONE
      · exfalso
        have hs := small sb hb0
        have hle := (UScalar.le_equiv _ _).mp hbig
        rw [U32.cast_Usize_val_eq, none_val] at hle
        simp [alloc.vec.Vec.len, NONE] at hle
        omega
      rw [if_neg hbig] at h
      obtain ⟨nd, hnd, h⟩ := (bind_eq_ok _ _ _).mp h
      have hndv := nodup_ok hnd
      simp only [BeamcProofs.Ssa.deref_val] at hndv
      simp only [absFx_f, hb0]
      split at h
      · rename_i hnd'
        obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
        have hr : o.map rowAbs = (absFx x arch).row 0 := row_ok ho
        rw [← hr]
        cases o with
        | none => cases Result.ok_injective h; simp
        | some r0 =>
          have hmt : (absFx x arch).movesOk p.val k01.val = true := by rw [← hmvv]; simpa using hm
          have hnt : nodupB sb.params.val = true := by rw [← hndv]; simpa using hnd'
          rw [hL r0 b h sb hb0]
          simp [hmt, hnt]
      · rename_i hnd'
        cases Result.ok_injective h
        have hnf : nodupB sb.params.val = false := by rw [← hndv]; simpa using hnd'
        rcases (absFx x arch).row 0 with _ | r0 <;> simp [hnf]
    · rename_i hm
      cases Result.ok_injective h
      have hmf : (absFx x arch).movesOk p.val k01.val = false := by rw [← hmvv]; simpa using hm
      rcases (absFx x arch).f.blocks.val[0]? with _ | b0 <;>
        rcases (absFx x arch).row 0 with _ | r0 <;> simp [hmf]
  unfold entryFrom
  split at h
  · rename_i hf
    have hf' : x.frame.val = 0 := by rw [hf]; rfl
    rw [if_pos (show (absFx x arch).frame = 0 from hf')]
    exact tail q _ (fun r0 c hc b0 hb0 => entry_loop0_all ar hb0 (small b0 hb0) hc) h
  rename_i hf
  have hf' : x.frame.val ≠ 0 := fun q => hf (UScalar.eq_of_val_eq (by rw [q]; rfl))
  rw [if_neg (show ¬ (absFx x arch).frame = 0 from hf')]
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [absFx_ops, ← op_ok ho]
  cases o with
  | none => cases Result.ok_injective h; simp
  | some mo =>
    cases mo
    case FrameEnter fr =>
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      have hcv : c.val = fr.val := by rw [lift_ok hc]; exact U32.cast_U64_val_eq fr
      split at h
      · rename_i he
        have hev : fr.val = x.frame.val := by rw [← hcv, he]
        dsimp only
        rw [if_pos (show fr.val = (absFx x arch).frame from hev)]
        obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
        have hpv := add1_ok _ _ hp
        rw [← hpv]
        exact tail p _ (fun r0 c hc b0 hb0 => entry_loop1_all ar hb0 (small b0 hb0) hc) h
      · rename_i he
        have hev : fr.val ≠ x.frame.val := fun q => he (UScalar.eq_of_val_eq (by rw [hcv, q]))
        cases Result.ok_injective h
        dsimp only
        rw [if_neg (show ¬ fr.val = (absFx x arch).frame from hev)]
        try simp
    all_goals (cases Result.ok_injective h; simp)

/-- **`entry_body` accepting checks the entry block's parameter count** (`NONE` bound, #1324): no
premise on the block is needed. -/
theorem entry_body_small {q : Usize} (h : mach_verify.cert.entry_body x q = .ok true) :
    ∀ b0 : ssa.SsaBlock, x.f.blocks.val[0]? = some b0 → b0.params.val.length < 4294967295 := by
  intro b0 hb0
  unfold mach_verify.cert.entry_body at h
  obtain ⟨k0, hk0, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨k01, hk01, h⟩ := (bind_eq_ok _ _ _).mp h
  have tail : ∀ (p : Usize) (L : RRow → Result Bool),
      (do
        if k01 < p then ok false
        else
          let b ← mach_verify.cert.Fx.moves_ok x p k01
          if b then
            let sb ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
              x.f.blocks 0#usize
            let i1 ← lift (UScalar.cast .Usize mach_verify.cert.NONE)
            if alloc.vec.Vec.len sb.params ≥ i1 then ok false
            else
              let s := alloc.vec.Vec.deref sb.params
              let b1 ← mach_verify.cert.nodup s
              if b1 then
                let o ← mach_verify.cert.Fx.row x 0#usize
                match o with
                | none => ok false
                | some r => L r
              else ok false
          else ok false : Result Bool) = .ok true →
      b0.params.val.length < 4294967295 := by
    intro p L h
    split at h
    · cases Result.ok_injective h
    obtain ⟨mv, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hi, hsb'⟩ := vidx_ok _ _ _ hsb
      have hsb0 : sb = b0 := by
        have e : x.f.blocks.val[0]? = some sb := by
          rw [hsb']; exact List.getElem?_eq_getElem hi
        rw [e] at hb0; exact Option.some.inj hb0
      subst hsb0
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi1v := lift_ok hi1
      subst hi1v
      by_cases hbig : alloc.vec.Vec.len sb.params ≥ UScalar.cast .Usize mach_verify.cert.NONE
      · rw [if_pos hbig] at h; cases Result.ok_injective h
      · have hle : ¬ (UScalar.cast .Usize mach_verify.cert.NONE).val ≤ (alloc.vec.Vec.len sb.params).val :=
          fun q => hbig ((UScalar.le_equiv _ _).mpr q)
        rw [U32.cast_Usize_val_eq, none_val] at hle
        simp [alloc.vec.Vec.len, NONE] at hle
        omega
    · cases Result.ok_injective h
  split at h
  · exact tail q _ h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => cases Result.ok_injective h
  | some mo =>
    cases mo
    case FrameEnter fr =>
      obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨p, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact tail p _ h
      · cases Result.ok_injective h
    all_goals cases Result.ok_injective h

/-- The extracted no-probe frame bound is the mirror's (`CertCheck.leafFrameMax`): the one place
the constant `LEAF_MAX_FRAME_NO_GROW` enters the Bridge. When the Rust constant changes,
re-extraction breaks this lemma only, and `leafFrameMax` follows. -/
theorem leaf_frame_max_val :
    (UScalar.cast .U64 abi_names.native_thunk.LEAF_MAX_FRAME_NO_GROW).val = leafFrameMax := by
  simp [abi_names.native_thunk.LEAF_MAX_FRAME_NO_GROW, leafFrameMax]

/-! ## `entry_cert` -/

/-- **`entry_cert`**, given the reading of `probe_ok` (`hprobe`, the stack-probe prologue). -/
theorem entry_cert_ok (ar : ArchRel x.a arch)
    (small : ∀ b0 : ssa.SsaBlock, x.f.blocks.val[0]? = some b0 → b0.params.val.length < 4294967295)
    (hprobe : ∀ {p : Bool}, mach_verify.cert.probe_ok x = .ok p → p = probeOk (absFx x arch))
    {b : Bool} (h : mach_verify.cert.entry_cert x = .ok b) : b = entryCert (absFx x arch) := by
  unfold mach_verify.cert.entry_cert at h
  simp only [lift, bind_ok] at h
  unfold entryCert
  split at h
  · rename_i hg
    have hgv : x.frame.val ≤ leafFrameMax := by
      rw [← leaf_frame_max_val]; exact (UScalar.le_equiv _ _).mp hg
    obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
    have e0 : b0 = entryBody (absFx x arch) 0 := entry_body_ok ar small hb0
    simp only [absFx_frame, hgv, decide_true, Bool.true_and]
    split at h
    · rename_i ht; cases Result.ok_injective h; rw [← e0, ht]; simp
    · rename_i ht
      have : b0 = false := by simpa using ht
      rw [← e0, this, Bool.false_or]
      obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
      have ep := hprobe hp
      rw [← ep]
      split at h
      · rename_i hpt; rw [show b = entryBody (absFx x arch) 5 from entry_body_ok ar small h, hpt]; rfl
      · rename_i hpt; cases Result.ok_injective h
        have : p = false := by simpa using hpt
        rw [this]; rfl
  · rename_i hg
    have hgv : ¬ x.frame.val ≤ leafFrameMax := by
      intro q; apply hg; apply (UScalar.le_equiv _ _).mpr
      rw [leaf_frame_max_val]; exact q
    simp only [absFx_frame, hgv, decide_false, Bool.false_and, Bool.false_or]
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    have ep := hprobe hp
    rw [← ep]
    split at h
    · rename_i hpt; rw [show b = entryBody (absFx x arch) 5 from entry_body_ok ar small h, hpt]; rfl
    · rename_i hpt; cases Result.ok_injective h
      have : p = false := by simpa using hpt
      rw [this]; rfl

end BeamcProofs.Sim.F0.CertBridge
