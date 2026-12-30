/-
  Phase 3 Front A-4 / A-5:
  1. Direct alignment bridge between `opt::regcheck::check_assignments_mach` /
     `build_loc_tables` (`RegCheckExt`) and production `mach::validate_regalloc_w`
     (`BeamcCore.Mach`), proving identical per-entry acceptance (`MachAssignOK`),
     identical location tables (`locs[v] = witnessLoc w v`), direct discharge of
     block definition coverage from `validate_regalloc_w_definitions`, and
     equivalence of `MachLowerLiveness.PhysLive` and `PhysMachRegAlloc.PhysMachAgreement`.
  2. Tightened `ValidatedPhysCfg` certificate chain (zero redundant `(loc, is_spill, htables)`,
     zero parallel `def_sites`/`rpo_index`/`missing_location` assumptions, and `calls`
     explicitly bound to production `opt.ir.is_call_like_w` / `lower_rt.instr_forces_spill_w`)
     + multi-step cross-block CFG induction composing `regcheck_cfg_sound_of_tab` with
     `MachLowerLiveness.validated_parallel_move_edge` over arbitrary finite cross-block
     CFG traces on real `Spec.Mach.PhysMach`.

  Standard Lean axioms only; no Cbv transitive imports.
-/
import BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc
import BeamcProofs.Sim.SsaToMach.MachLowerLiveness

namespace BeamcProofs.Sim.SsaToMach.PhysMachRegCheckBridge

open Aeneas Aeneas.Std Result ControlFlow WP
open BeamcCore.Opt BeamcCore.Mach
open BeamcCore.Opt.RegProofs
open BeamcCore.Opt.InterfProofs (usesOf defsOf sideOf dsN bmem)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok cast_usize deref_val)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Spec.Mach (Loc PhysMach)
open BeamcProofs.Sim.SsaToMach.RegAllocSound
open BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc
open BeamcProofs.Sim.SsaToMach.MachLowerLocations
open BeamcProofs.Sim.SsaToMach.MachLowerLiveness
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects
open BeamcProofs.Sim.SsaToMach.MachLowerMoveValues
open BeamcProofs.Sim.SsaToMach.MachLowerParallel

/-! ## Section 1: `mach.validate_regalloc_w` ↔ `opt.regcheck.check_assignments_mach` Bridge -/

private theorem checked_reg_mem {registers : Slice U8} {r : U8} {flag : Bool}
    (run : mach.register_allowed registers r = ok flag) :
    flag = true ↔ r.val ∈ registers.val.map (·.val) := by
  simpa only [run, WP.spec_ok] using register_allowed_spec registers r

private theorem hcast_u32_to_i64_val (v : U32) :
    (UScalar.hcast .I64 v).val = (v.val : Int) := by
  rw [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq]
  have hlt : v.val < 4294967296 := v.bv.isLt
  apply Int.bmod_eq_of_le
  · norm_num
  · omega

private theorem list_take_succ_eq {α : Type _} (l : List α) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

/-- Strong loop-0 invariant for `mach.validate_regalloc_w_loop0`:
on acceptance (`ok1 = true`, `fpr = false`), every entry of `w.assignments` satisfies
`MachAssignOK`, `locs.val.length = f.val_types.val.length`, and every `v < f.val_types.val.length`
maps to `some (witnessLoc w v)`. -/
theorem validate_regalloc_w_loop0_full
    {f : ssa.SsaFunction} {t : Target} {w : witness.FuncRegAllocWitness}
    {regs : beamc_core.mach.RegInfo} {empty output : alloc.vec.Vec (Option witness.PhysLoc)}
    (tables : mach.reg_info t = ok regs)
    (hemptyLen : empty.val.length = f.val_types.val.length)
    (hemptyNone : ∀ v < f.val_types.val.length, empty.val[v]? = some none)
    (run : mach.validate_regalloc_w_loop0 f.val_types w.frame_size w.assignments
      regs.alloc regs.falloc f.val_types.len empty (-1)#i64 true false 0#usize =
      ok (output, true, false)) :
    output.val.length = f.val_types.val.length ∧
    (∀ k < w.assignments.val.length, MachAssignOK f.val_types.val w t k) ∧
    (∀ v < f.val_types.val.length, output.val[v]? = some (witnessLoc w v)) := by
  obtain ⟨gprs, fprs⟩ := reg_info_tables tables
  unfold mach.validate_regalloc_w_loop0 at run
  refine loop_success _
    (fun (locs, prev, accept, badFloat, idx) =>
      ∃ hidxLe : idx.val ≤ w.assignments.val.length,
      (accept = true → badFloat = false →
        locs.val.length = f.val_types.val.length ∧
        (∀ k < idx.val, MachAssignOK f.val_types.val w t k) ∧
        (idx.val = 0 → prev.val = -1) ∧
        (∀ h : 0 < idx.val, prev.val = ((w.assignments.val[idx.val - 1]'(by omega)).1.val : Int)) ∧
        (∀ v < f.val_types.val.length,
          locs.val[v]? = some (((w.assignments.val.take idx.val).find?
            (fun p => decide (p.1.val = v))).map Prod.snd))))
    (fun (locs, accept, badFloat) =>
      accept = true → badFloat = false →
        locs.val.length = f.val_types.val.length ∧
        (∀ k < w.assignments.val.length, MachAssignOK f.val_types.val w t k) ∧
        (∀ v < f.val_types.val.length, locs.val[v]? = some (witnessLoc w v)))
    ?_ ?_ _ _ ?_ run rfl rfl
  · rintro ⟨locs, prev, accept, badFloat, idx⟩ next ⟨hidxLe, hinv⟩ step
    simp only [mach.validate_regalloc_w_loop0.body, lift, bind_ok] at step
    split at step
    · rename_i hlt
      have hidxLt : idx.val < w.assignments.val.length := by scalar_tac
      obtain ⟨⟨v, loc⟩, hvRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨written, nextPrev, nextAccept, nextBadFloat⟩, changeAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨nextIdx, hadv, finished⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective finished
      have hnextIdx : nextIdx.val = idx.val + 1 := add1_ok _ _ hadv
      obtain ⟨_, hvEq⟩ := vidx_ok _ _ _ hvRead
      have hpairEq : w.assignments.val[idx.val] = (v, loc) := hvEq.symm
      refine ⟨by omega, fun hacc hfp => ?_⟩
      split at changeAt
      · cases Result.ok_injective changeAt; cases hacc
      · rename_i hgtPrev
        split at changeAt
        · cases Result.ok_injective changeAt; cases hacc
        · rename_i hvInRange
          obtain ⟨ty, htyRead, changeAt⟩ := (bind_eq_ok _ _ _).mp changeAt
          obtain ⟨⟨valid, wrongClass⟩, checked, changeAt⟩ := (bind_eq_ok _ _ _).mp changeAt
          obtain ⟨⟨old, back⟩, hupdate, hfinal⟩ := (bind_eq_ok _ _ _).mp changeAt
          cases Result.ok_injective hfinal
          obtain ⟨htyLt, htyEq⟩ := vidx_ok _ _ _ htyRead
          have hvLt : v.val < f.val_types.val.length := by
            simpa only [cast_usize] using htyLt
          have htyAt : f.val_types.val[v.val]'hvLt = ty := by
            simpa only [cast_usize] using htyEq.symm
          obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ old back hupdate
          subst nextAccept; subst nextBadFloat
          have haccepted : accept = true ∧ badFloat = false ∧ MachLocOK t ty w.frame_size loc := by
            cases loc with
            | Reg reg =>
              simp only [mach.is_fpr, beamc_core.mach.FPR_BASE, bind_ok] at checked
              split at checked
              · rename_i isFloat
                obtain ⟨member, allowedReg, checked⟩ := (bind_eq_ok _ _ _).mp checked
                obtain ⟨mismatch, sameType, checked⟩ := (bind_eq_ok _ _ _).mp checked
                have fields := Prod.mk.inj (Result.ok_injective checked)
                have low : ¬ reg.val < 32 := by
                  have hge : reg ≥ 32#u8 := of_decide_eq_true isFloat
                  change reg.val ≥ 32 at hge; omega
                obtain ⟨priorSafe, classSafe⟩ := Bool.or_eq_false_iff.mp fields.2
                obtain ⟨regAllowed, typeMatches⟩ := Bool.or_eq_false_iff.mp classSafe
                have memberTrue : member = true := by
                  cases member <;> simp at regAllowed ⊢
                have typeEq : ty = .F64 := by
                  rw [typeMatches] at sameType
                  cases ty <;>
                    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]
                      at sameType ⊢
                exact ⟨fields.1, priorSafe, by
                  simp only [MachLocOK, ite_eq_right low]
                  exact ⟨typeEq, fprs ▸ (checked_reg_mem allowedReg).mp memberTrue⟩⟩
              · rename_i isGeneral
                obtain ⟨member, allowedReg, checked⟩ := (bind_eq_ok _ _ _).mp checked
                have fields := Prod.mk.inj (Result.ok_injective checked)
                have low : reg.val < 32 := by
                  have hge : ¬ (reg ≥ 32#u8) := fun h => isGeneral (decide_eq_true h)
                  change ¬ (reg.val ≥ 32) at hge; omega
                have left := Bool.and_eq_true_iff.mp fields.1
                exact ⟨left.1, fields.2, by
                  simp only [MachLocOK, ite_eq_left low]
                  exact gprs ▸ (checked_reg_mem allowedReg).mp left.2⟩
            | SpillSlot off =>
              obtain ⟨flag, checkOffset, checked⟩ := (bind_eq_ok _ _ _).mp checked
              have fields := Prod.mk.inj (Result.ok_injective checked)
              rw [fields.1] at checkOffset
              split at checkOffset
              · cases Result.ok_injective checkOffset
              · rename_i nonnegative
                obtain ⟨rem, modRun, aligned⟩ := (bind_eq_ok _ _ _).mp checkOffset
                split at aligned
                · cases Result.ok_injective aligned
                · rename_i zeroRem
                  obtain ⟨last, sum, within⟩ := (bind_eq_ok _ _ _).mp aligned
                  split at within
                  · cases Result.ok_injective within
                  · rename_i notTooFar
                    have accepted := Result.ok_injective within
                    have offNonnegative : 0 ≤ off.val := by
                      have hnl : ¬ (off.val < 0) := nonnegative; omega
                    have modSpec := I32.rem_spec off (y := 8#i32) (by decide)
                    rw [modRun, WP.spec_ok] at modSpec
                    have plus := IScalar.add_equiv (IScalar.cast .I64 off) 8#i64
                    rw [sum] at plus
                    simp at plus
                    have remainderZero : rem.val = 0 := by
                      have hne : ¬ (rem != 0#i32) = true := zeroRem
                      have : rem = 0#i32 := by
                        by_contra h
                        exact hne (bne_iff_ne.mpr h)
                      rw [this]; rfl
                    have alignedOffset : off.val % 8 = 0 := by
                      rw [← Int.tmod_eq_emod_of_nonneg offNonnegative]
                      have hm : off.val.tmod 8 = rem.val := modSpec.symm
                      omega
                    have frameCast := hcast_u32_to_i64_val w.frame_size
                    have fitsFrame : last.val ≤ (UScalar.hcast .I64 w.frame_size).val :=
                      le_of_not_gt notTooFar
                    rw [frameCast, plus.2.2.1] at fitsFrame
                    exact ⟨accepted, fields.2, offNonnegative, alignedOffset, fitsFrame⟩
          obtain ⟨hLenPrev, hOkPrev, hPrev0, hPrevPos, hMapPrev⟩ :=
            hinv haccepted.1 haccepted.2.1
          have hgtInt : prev.val < (v.val : Int) := by
            have h1 : ¬ (UScalar.hcast .I64 v).val ≤ prev.val := hgtPrev
            rw [hcast_u32_to_i64_val] at h1
            omega
          have hOkCur : MachAssignOK f.val_types.val w t idx.val := by
            refine ⟨hidxLt, fun hpos => ?_, ?_, ?_⟩
            · have hp := hPrevPos hpos
              have hcurId : (w.assignments.val[idx.val]).1 = v := congrArg Prod.fst hpairEq
              rw [hcurId]; omega
            · have hcurId : (w.assignments.val[idx.val]).1 = v := congrArg Prod.fst hpairEq
              rw [hcurId]; exact hvLt
            · have hcurId : (w.assignments.val[idx.val]).1 = v := congrArg Prod.fst hpairEq
              have hcurLoc : (w.assignments.val[idx.val]).2 = loc := congrArg Prod.snd hpairEq
              simp only [hcurId, hcurLoc, htyAt]
              exact haccepted.2.2
          have hStrictPrev : ∀ j (hj : j < idx.val), (w.assignments.val[j]'(Nat.lt_trans hj hidxLt)).1.val < v.val := by
            intro j hj
            have hmono : ∀ a b (ha : a ≤ idx.val) (hb : b ≤ idx.val), a < b →
                (w.assignments.val[a]'(Nat.lt_of_le_of_lt ha hidxLt)).1.val <
                  (w.assignments.val[b]'(Nat.lt_of_le_of_lt hb hidxLt)).1.val := by
              intro a b ha hb hab
              induction b with
              | zero => omega
              | succ b ih =>
                have hstepLt : (w.assignments.val[b]'(by omega)).1.val < (w.assignments.val[b + 1]'(by omega)).1.val := by
                  have hnextOk : MachAssignOK f.val_types.val w t (b + 1) := by
                    by_cases hlt1 : b + 1 < idx.val
                    · exact hOkPrev (b + 1) hlt1
                    · have hbEq : b + 1 = idx.val := by omega
                      rw [hbEq]; exact hOkCur
                  exact hnextOk.2.1 (Nat.zero_lt_succ b)
                by_cases hab' : a = b
                · subst hab'; exact hstepLt
                · exact Nat.lt_trans (ih (by omega) (by omega)) hstepLt
            have hltV := hmono j idx.val (Nat.le_of_lt hj) le_rfl hj
            rwa [congrArg Prod.fst hpairEq] at hltV
          have hfindNone : (w.assignments.val.take idx.val).find? (fun p => decide (p.1.val = v.val)) = none := by
            rw [List.find?_eq_none]
            intro p hpMem
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpMem
            have hjLt : j < idx.val := by
              have : (w.assignments.val.take idx.val).length = idx.val := List.length_take_of_le (Nat.le_of_lt hidxLt)
              omega
            have hget : (w.assignments.val.take idx.val)[j]'hj = w.assignments.val[j]'(Nat.lt_trans hjLt hidxLt) := List.getElem_take
            rw [hget]
            have hne := Nat.ne_of_lt (hStrictPrev j hjLt)
            intro hdec; exact hne (of_decide_eq_true hdec)
          refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, hLenPrev], ?_, ?_, ?_, ?_⟩
          · intro k hk
            by_cases hke : k < idx.val
            · exact hOkPrev k hke
            · have : k = idx.val := by omega
              subst this; exact hOkCur
          · intro h0; omega
          · intro _
            have hsub : nextIdx.val - 1 = idx.val := by omega
            simp only [hsub, hpairEq, hcast_u32_to_i64_val]
          · intro u hu
            rw [hnextIdx, list_take_succ_eq w.assignments.val hidxLt, List.find?_append,
              alloc.vec.Vec.set_val_eq, List.getElem?_set]
            have hcastV : (UScalar.cast .Usize v).val = v.val := cast_usize v
            rw [hcastV]
            by_cases huv : v.val = u
            · subst huv
              have huLen : v.val < locs.val.length := hLenPrev.symm ▸ hu
              simp [huLen, hfindNone, hpairEq]
            · simp only [huv, ↓reduceIte, hpairEq]
              have hdec : decide (v.val = u) = false := decide_eq_false huv
              simp only [List.find?_cons, hdec, List.find?_nil, Option.or_none]
              exact hMapPrev u hu
    · cases Result.ok_injective step
  · rintro ⟨locs, prev, accept, badFloat, idx⟩ final ⟨hidxLe, hinv⟩ step
    simp only [mach.validate_regalloc_w_loop0.body, lift, bind_ok] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      cases Result.ok_injective step
      intro hacc hfp
      have hidxEq : idx.val = w.assignments.val.length := by scalar_tac
      obtain ⟨hLen, hOk, _, _, hMap⟩ := hinv hacc hfp
      refine ⟨hLen, fun k hk => hOk k (hidxEq.symm ▸ hk), fun v hv => ?_⟩
      have hm := hMap v hv
      rw [hidxEq, List.take_length] at hm
      exact hm
  · refine ⟨Nat.zero_le _, fun _ _ => ⟨hemptyLen, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _), fun v hv => ?_⟩⟩
    simpa [List.take] using hemptyNone v hv

/-- Helper: `opt.regcheck.check_assignment_mach` returns `ASSIGN_OK` whenever `MachAssignOK` holds. -/
private theorem check_assignment_mach_ok_of_machAssignOK
    (vt : Slice ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target)
    (k : Std.Usize) (hk : k.val < w.assignments.val.length)
    (hok : MachAssignOK vt.val w t k.val) :
    opt.regcheck.check_assignment_mach vt w t k = ok opt.regcheck.ASSIGN_OK := by
  obtain ⟨_, hsort, hvLt, hloc⟩ := hok
  have htail : ∀ (v : ssa.ValId) (l : witness.PhysLoc) (hv : v.val < vt.val.length),
      MachLocOK t (vt.val[v.val]'hv) w.frame_size l →
      (match l with
       | witness.PhysLoc.Reg r =>
         if r >= 32#u8 then do
           let i3 ← lift (UScalar.cast .Usize v)
           let vty ← Slice.index_usize vt i3
           let b ← opt.regcheck.value_in_fpr vty
           if b then do
             let s ← opt.regcheck.allocatable t true
             let b1 ← opt.regcheck.in_set s r
             if b1 then ok opt.regcheck.ASSIGN_OK else ok opt.regcheck.ASSIGN_BAD_REG
           else ok opt.regcheck.ASSIGN_BAD_REG
         else do
           let s ← opt.regcheck.allocatable t false
           let b1 ← opt.regcheck.in_set s r
           if b1 then ok opt.regcheck.ASSIGN_OK else ok opt.regcheck.ASSIGN_BAD_REG
       | witness.PhysLoc.SpillSlot off =>
         if off < 0#i32 then ok opt.regcheck.ASSIGN_BAD_SLOT
         else do
           let i3 ← off % 8#i32
           if i3 != 0#i32 then ok opt.regcheck.ASSIGN_BAD_SLOT
           else do
             let i4 ← lift (IScalar.hcast .U64 off)
             let i5 ← i4 + 8#u64
             let i6 ← lift (UScalar.cast .U64 w.frame_size)
             if i5 > i6 then ok opt.regcheck.ASSIGN_BAD_SLOT
             else ok opt.regcheck.ASSIGN_OK) = ok opt.regcheck.ASSIGN_OK := by
    intro v l hv hl
    cases l with
    | Reg r =>
      dsimp only
      simp only [MachLocOK] at hl
      by_cases hr : r.val < 32
      · have hnotGe : ¬ (r >= 32#u8) := by scalar_tac
        rw [ite_eq_right hnotGe]
        simp only [hr, ↓reduceIte] at hl
        obtain ⟨s, hs, hsm⟩ := allocatable_eq t false
        rw [hs, bind_ok]
        obtain ⟨b1, hb1, hb1Eq⟩ := (RegProofs.spec_iff_ok _ _).mp (in_set_spec s r)
        rw [hb1, bind_ok]
        have hb1True : b1 = true := hb1Eq.mpr (hsm ▸ hl)
        simp [hb1True]
      · have hge : r >= 32#u8 := by scalar_tac
        rw [ite_eq_left hge]
        simp only [hr, ↓reduceIte] at hl
        obtain ⟨htyF64, hrMem⟩ := hl
        simp only [lift, bind_ok]
        have hidxOk : Slice.index_usize vt (UScalar.cast .Usize v) = ok (vt.val[v.val]'hv) := by
          obtain ⟨y, hy, hyEq⟩ := (RegProofs.spec_iff_ok _ _).mp
            (Slice.index_usize_spec vt (UScalar.cast .Usize v) (by rw [cast_usize]; exact hv))
          rw [hy]
          congr 1
          simpa only [cast_usize] using hyEq
        rw [hidxOk, bind_ok, htyF64]
        simp only [opt.regcheck.value_in_fpr, bind_ok, ↓reduceIte]
        obtain ⟨s, hs, hsm⟩ := allocatable_eq t true
        rw [hs, bind_ok]
        obtain ⟨b1, hb1, hb1Eq⟩ := (RegProofs.spec_iff_ok _ _).mp (in_set_spec s r)
        rw [hb1, bind_ok]
        have hb1True : b1 = true := hb1Eq.mpr (hsm ▸ hrMem)
        simp [hb1True]
    | SpillSlot off =>
      dsimp only
      simp only [MachLocOK] at hl
      obtain ⟨hnonneg, hmod, hfit⟩ := hl
      have hnotLt : ¬ (off < 0#i32) := by scalar_tac
      rw [ite_eq_right hnotLt]
      obtain ⟨rem, hrem, hremVal⟩ := (RegProofs.spec_iff_ok _ _).mp (I32.rem_spec off (y := 8#i32) (by decide))
      rw [hrem, bind_ok]
      have hremZero : rem = 0#i32 := by
        apply IScalar.eq_of_val_eq
        rw [hremVal, Int.tmod_eq_emod_of_nonneg hnonneg]
        exact hmod
      have hnotNe : ¬ (rem != 0#i32) := by simp [hremZero]
      rw [ite_eq_right hnotNe]
      have hoffMax : off.val < 2 ^ (IScalarTy.I32.numBits - 1) := off.hBounds.2
      have hbits : IScalarTy.I32.numBits = 32 := rfl
      rw [hbits] at hoffMax
      obtain ⟨u, hu, huv⟩ := (RegProofs.spec_iff_ok _ _).mp
        (IScalar.hcast_inBounds_spec .U64 off ⟨hnonneg, by scalar_tac⟩)
      simp only [lift] at hu ⊢
      rw [hu, bind_ok]
      obtain ⟨u5, hu5, hu5v⟩ := (RegProofs.spec_iff_ok _ _).mp
        (UScalar.add_spec (x := u) (y := 8#u64) (by scalar_tac))
      rw [hu5, bind_ok]
      have hnotGt : ¬ (u5 > UScalar.cast .U64 w.frame_size) := by
        have hcastFs : (UScalar.cast .U64 w.frame_size).val = w.frame_size.val := by scalar_tac
        have huNat : (u.val : Int) = off.val := huv
        have hu5Nat : u5.val = u.val + 8 := hu5v
        change ¬ (u5.val > (UScalar.cast .U64 w.frame_size).val)
        omega
      simp only [bind_ok, ite_eq_right hnotGt]
  have hspec : opt.regcheck.check_assignment_mach vt w t k ⦃ c => c = opt.regcheck.ASSIGN_OK ⦄ := by
    unfold opt.regcheck.check_assignment_mach
    step as ⟨v0, l0, hp⟩
    have hv0Lt : v0.val < vt.val.length := by
      simpa only [← hp] using hvLt
    have hloc0 : MachLocOK t (vt.val[v0.val]'hv0Lt) w.frame_size l0 := by
      simpa only [← hp] using hloc
    by_cases hkPos : k > 0#usize
    · rw [ite_eq_left hkPos]
      have hk0 : 0 < k.val := by scalar_tac
      step as ⟨km1, hkm1⟩
      step as ⟨vi0, li0, hpPrev⟩
      have hprevLt : vi0.val < v0.val := by
        have hs := hsort hk0
        have hkm1Eq : km1.val = k.val - 1 := by scalar_tac
        have hviEq : (w.assignments.val[k.val - 1]'(by omega)).1 = vi0 := by
          simpa only [← hkm1Eq] using (congrArg Prod.fst hpPrev).symm
        have hvEq : (w.assignments.val[k.val]).1 = v0 := (congrArg Prod.fst hp).symm
        rw [hviEq, hvEq] at hs; exact hs
      have hnotUnsort : ¬ (vi0 >= v0) := by change ¬ (vi0.val ≥ v0.val); omega
      rw [ite_eq_right hnotUnsort]
      step as ⟨i1, hi1⟩
      have hnotGe : ¬ (i1 >= Slice.len vt) := by
        change ¬ (i1.val ≥ vt.val.length)
        have : i1.val = v0.val := by scalar_tac
        omega
      rw [ite_eq_right hnotGe]
      exact (RegProofs.spec_iff_ok _ _).mpr ⟨opt.regcheck.ASSIGN_OK, htail v0 l0 hv0Lt hloc0, rfl⟩
    · rw [ite_eq_right hkPos]
      step as ⟨i1, hi1⟩
      have hnotGe : ¬ (i1 >= Slice.len vt) := by
        change ¬ (i1.val ≥ vt.val.length)
        have : i1.val = v0.val := by scalar_tac
        omega
      rw [ite_eq_right hnotGe]
      exact (RegProofs.spec_iff_ok _ _).mpr ⟨opt.regcheck.ASSIGN_OK, htail v0 l0 hv0Lt hloc0, rfl⟩
  obtain ⟨c, hrun, hc⟩ := (RegProofs.spec_iff_ok _ _).mp hspec
  exact hc ▸ hrun

/-- Completeness of `opt.regcheck.check_assignments_mach` with respect to `MachAssignOK`. -/
theorem check_assignments_mach_ok_of_machAssignOK
    (vt : Slice ssa.ValType) (w : witness.FuncRegAllocWitness) (t : Target)
    (hall : ∀ k < w.assignments.val.length, MachAssignOK vt.val w t k) :
    opt.regcheck.check_assignments_mach vt w t = ok opt.regcheck.ASSIGN_OK := by
  have hspec : opt.regcheck.check_assignments_mach vt w t ⦃ c => c = opt.regcheck.ASSIGN_OK ⦄ := by
    unfold opt.regcheck.check_assignments_mach opt.regcheck.check_assignments_mach_loop
    apply loop.spec_decr_nat (fun (x : Std.U8 × Std.Usize) => w.assignments.val.length - x.2.val)
      (fun x => x.2.val ≤ w.assignments.val.length ∧ x.1 = opt.regcheck.ASSIGN_OK)
    · rintro ⟨res, k⟩ ⟨hkLe, hres⟩
      simp only [opt.regcheck.check_assignments_mach_loop.body]
      split
      · rename_i hlt
        have hkLt : k.val < w.assignments.val.length := by scalar_tac
        rw [check_assignment_mach_ok_of_machAssignOK vt w t k hkLt (hall k.val hkLt), bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := (RegProofs.spec_iff_ok _ _).mp
          (UScalar.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hk1, bind_ok]
        simp only [WP.spec_ok]
        have hk1Eq : k1.val = k.val + 1 := hk1v
        exact ⟨⟨by omega, trivial⟩, by omega⟩
      · simp only [WP.spec_ok]; exact hres
    · exact ⟨Nat.zero_le _, rfl⟩
  obtain ⟨c, hrun, hc⟩ := (RegProofs.spec_iff_ok _ _).mp hspec
  exact hc ▸ hrun

/-- **Flagship P2-1 Bridge (`mach.validate_regalloc_w` ↔ `opt.regcheck.check_assignments_mach` +
`build_loc_tables`):**
Every witness accepted by production `mach.validate_regalloc_w` is guaranteed to:
1. Pass `opt.regcheck.check_assignments_mach` with `ASSIGN_OK`;
2. Succeed in `opt.regcheck.build_loc_tables f.val_types.len w = ok (loc, is_spill)` with
   `LocTableAgrees w loc.val is_spill.val`;
3. Produce a `locs` table of identical length `f.val_types.val.length` agreeing pointwise with
   `witnessLoc w` (and hence with `(loc, is_spill)` via `locIndexNat` / `isSpillLoc`). -/
theorem validate_regalloc_w_implies_check_assignments_mach
    {f : ssa.SsaFunction} {live : lower_rt.Liveness} {webs : lower_rt.BsWebs}
    {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (hval : mach.validate_regalloc_w f live webs t w = ok (.Ok locs)) :
    opt.regcheck.check_assignments_mach (alloc.vec.Vec.deref f.val_types) w t =
      ok opt.regcheck.ASSIGN_OK ∧
    (∀ k < w.assignments.val.length, MachAssignOK f.val_types.val w t k) ∧
    locs.val.length = f.val_types.val.length ∧
    (∀ v < f.val_types.val.length, locs.val[v]? = some (witnessLoc w v)) ∧
    (∃ loc is_spill,
      opt.regcheck.build_loc_tables f.val_types.len w = ok (loc, is_spill) ∧
      loc.val.length = locs.val.length ∧
      is_spill.val.length = locs.val.length ∧
      LocTableAgrees w loc.val is_spill.val) := by
  obtain ⟨_, _, _, ri, empty, _, hri, hresize, hloop0, _, _⟩ := validate_regalloc_w_checks hval
  have hresSpec := alloc.vec.Vec.resize_spec
    (core.option.Option.Insts.CoreCloneClone witness.PhysLoc.Insts.CoreCloneClone)
    (alloc.vec.Vec.new (Option witness.PhysLoc)) f.val_types.len none rfl
  rw [hresize, WP.spec_ok] at hresSpec
  have hemptyLen : empty.val.length = f.val_types.val.length := by
    simp [hresSpec, List.resize, alloc.vec.Vec.new]
  have hemptyNone : ∀ v < f.val_types.val.length, empty.val[v]? = some none := by
    intro v hv
    simp [hresSpec, List.resize, alloc.vec.Vec.new, hv]
  obtain ⟨hLen, hall, hMap⟩ := validate_regalloc_w_loop0_full hri hemptyLen hemptyNone hloop0
  have hassign : opt.regcheck.check_assignments_mach (alloc.vec.Vec.deref f.val_types) w t =
      ok opt.regcheck.ASSIGN_OK := by
    apply check_assignments_mach_ok_of_machAssignOK
    simpa only [BeamcProofs.Ssa.deref_val] using hall
  obtain ⟨loc, is_spill, htabs, hlocLen, hspLen, hagrees⟩ :=
    build_loc_tables_spec hall (nv := f.val_types.len) rfl
  exact ⟨hassign, hall, hLen, hMap, ⟨loc, is_spill, htabs, by rw [hlocLen, hLen]; rfl,
    by rw [hspLen, hLen]; rfl, hagrees⟩⟩

/-- Exact equivalence between `MachLowerLiveness.PhysLive` (over `mach.validate_regalloc_w`'s
table `locs`) and `PhysMachRegAlloc.PhysMachAgreement` (over `w` and a live-set predicate `live`)
whenever `values` represents `live` on `[0, f.val_types.val.length)`. -/
theorem physLive_iff_physMachAgreement
    {f : ssa.SsaFunction} {w : witness.FuncRegAllocWitness} {t : Target}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (hall : ∀ k < w.assignments.val.length, MachAssignOK f.val_types.val w t k)
    (hMap : ∀ v < f.val_types.val.length, locs.val[v]? = some (witnessLoc w v))
    {values : List ssa.ValId} {live : Nat → Bool}
    (hLiveAlign : ∀ v, live v = true ↔ ∃ id ∈ values, id.val = v)
    (hValuesIn : ∀ id ∈ values, id.val < f.val_types.val.length)
    {env : SsaEnv UInt64} {m : PhysMach} :
    PhysLive locs values env m ↔ PhysMachAgreement w live env m := by
  constructor
  · intro hlive v hv
    obtain ⟨id, hidMem, rfl⟩ := (hLiveAlign v).mp hv
    obtain ⟨loc, hloc, hread⟩ := hlive id hidMem
    have hlt := hValuesIn id hidMem
    rw [hMap id.val hlt] at hloc
    have hwl : witnessLoc w id.val = some loc := Option.some.inj hloc
    exact ⟨loc, hwl, hread⟩
  · intro hag id hidMem
    have hlive : live id.val = true := (hLiveAlign id.val).mpr ⟨id, hidMem, rfl⟩
    obtain ⟨loc, hwl, hread⟩ := hag id.val hlive
    have hlt := (witnessLoc_machLocOK hall hwl).1
    refine ⟨loc, ?_, hread⟩
    rw [hMap id.val hlt, hwl]

/-- Production `mach.validate_regalloc_w` directly guarantees that EVERY block parameter and
EVERY instruction definition in EVERY block of `f` has an in-range `ValId` and a valid
`witnessLoc w` — completely discharging `opt.cfg.def_sites` + `opt.regcheck.missing_location`
without needing reachability (`rpo_index`) or `NoMulti` side assumptions! -/
theorem validate_regalloc_w_defs_have_witnessLoc
    {f : ssa.SsaFunction} {live : lower_rt.Liveness} {webs : lower_rt.BsWebs}
    {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (hval : mach.validate_regalloc_w f live webs t w = ok (.Ok locs))
    {b : Nat} {blk : ssa.SsaBlock} (hblk : f.blocks.val[b]? = some blk) :
    (∀ p ∈ blk.params.val, p.val < f.val_types.val.length ∧ ∃ l, witnessLoc w p.val = some l) ∧
    (∀ k (hk : k < blk.instrs.val.length) (d : ssa.ValId),
      MachLowerDefinitions.Defines (blk.instrs.val[k]'hk) d →
      d.val < f.val_types.val.length ∧ ∃ l, witnessLoc w d.val = some l) := by
  obtain ⟨_, _, hlocsLen, hlocsMap, _⟩ := validate_regalloc_w_implies_check_assignments_mach hval
  have hdef := MachLowerDefinitions.validate_regalloc_w_definitions hval b blk hblk
  have resolve : ∀ id : ssa.ValId, (∃ loc, locs.val[id.val]? = some (some loc)) →
      id.val < f.val_types.val.length ∧ ∃ l, witnessLoc w id.val = some l := by
    rintro id ⟨loc, hloc⟩
    have hlt : id.val < f.val_types.val.length := by
      have h := (List.getElem?_eq_some_iff.mp hloc).1
      omega
    rw [hlocsMap id.val hlt] at hloc
    exact ⟨hlt, loc, Option.some.inj hloc⟩
  refine ⟨fun p hp => resolve p (hdef.1 p hp), fun k hk d hd => ?_⟩
  exact resolve d (hdef.2 k (blk.instrs.val[k]'hk) (List.getElem?_eq_getElem hk) d hd)

private theorem lower_rt_push_all_nil_spec (s : Slice ssa.ValId) :
    ∃ out, lower_rt.push_all (alloc.vec.Vec.new ssa.ValId) s = ok out ∧ out.val = s.val := by
  have hspec : lower_rt.push_all (alloc.vec.Vec.new ssa.ValId) s ⦃ out => out.val = s.val ⦄ := by
    unfold lower_rt.push_all lower_rt.push_all_loop
    apply loop.spec_decr_nat (fun (x : alloc.vec.Vec ssa.ValId × Usize) => s.val.length - x.2.val)
      (fun x => x.2.val ≤ s.val.length ∧ x.1.val = s.val.take x.2.val)
    · rintro ⟨out, i⟩ ⟨hiLe, hout⟩
      simp only [lower_rt.push_all_loop.body]
      split
      · rename_i hlt
        have hiLt : i.val < s.val.length := by scalar_tac
        dsimp only at hiLe hout
        have hlenOut : out.val.length < Usize.max := by
          have : out.val.length = i.val := by rw [hout, List.length_take]; omega
          have : s.val.length ≤ Usize.max := s.property
          omega
        step as ⟨v, hv⟩
        step as ⟨out1, hout1⟩
        step as ⟨i1, hi1⟩
        have hout1Eq : out1.val = s.val.take i1.val := by
          have hi1v : i1.val = i.val + 1 := by scalar_tac
          rw [hout1, hout, hv, hi1v, List.take_succ_eq_append_getElem hiLt]
        exact ⟨by scalar_tac, hout1Eq, by scalar_tac⟩
      · rename_i hge
        have hiEq : i.val = s.val.length := by scalar_tac
        simp only [WP.spec_ok]
        simpa only [hiEq, List.take_length] using hout
    · exact ⟨Nat.zero_le _, rfl⟩
  exact (RegProofs.spec_iff_ok _ _).mp hspec

private theorem opt_ir_push_all_val {s : Slice ssa.ValId} {init out : alloc.vec.Vec ssa.ValId}
    (hrun : opt.ir.push_all s init = ok out) : out.val = init.val ++ s.val := by
  unfold opt.ir.push_all opt.ir.push_all_loop at hrun
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (o, k) => o.val ++ s.val.drop k.val = init.val ++ s.val)
    (fun o => o.val = init.val ++ s.val) ?_ ?_ _ _ (by simp) hrun
  · rintro ⟨o, k⟩ ⟨o1, k1⟩ hinv hstep
    simp only [opt.ir.push_all_loop.body] at hstep
    split at hstep
    · obtain ⟨v, hv, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hpush, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hadd, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      obtain ⟨hkLt, hvEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
      change o1.val ++ s.val.drop k1.val = _
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, BeamcProofs.Ssa.add1_ok _ _ hadd,
        List.append_assoc, List.singleton_append, hvEq, ← List.drop_eq_getElem_cons hkLt]
      exact hinv
    · cases Result.ok_injective hstep
  · rintro ⟨o, k⟩ fin hinv hstep
    simp only [opt.ir.push_all_loop.body] at hstep
    split at hstep
    · iterate 3
        obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
    · rename_i hge
      cases Result.ok_injective hstep
      change ¬ k.val < s.val.length at hge
      simpa only [List.drop_of_length_le (Nat.le_of_not_lt hge), List.append_nil] using hinv

/-- **Carbon #447 P3-1 Bridge (`defsOf` ↔ `MachLowerDefinitions.Defines`):**
Every SSA value index `d ∈ defsOf ins` (from `opt.ir.instr_defs`) is also a production
`MachLowerDefinitions.Defines ins id` (from `lower_rt.instr_defs`) with `id.val = d`. -/
theorem defsOf_implies_machLower_defines {ins : ssa.SsaInstr} {d : Nat}
    (hd : d ∈ defsOf ins) :
    ∃ id : ssa.ValId, id.val = d ∧ MachLowerDefinitions.Defines ins id := by
  unfold defsOf at hd
  split at hd
  · rename_i hex
    set ds := hex.choose
    have hds : opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok ds := hex.choose_spec
    simp only [dsN, List.mem_map] at hd
    obtain ⟨id, hidMem, rfl⟩ := hd
    refine ⟨id, rfl, ?_⟩
    cases ins with
    | CallDirect dsts _ _ _ =>
      simp only [opt.ir.instr_defs] at hds
      have hval := opt_ir_push_all_val hds
      rw [hval] at hidMem
      have hidS : id ∈ dsts.deref.val := by simpa [alloc.vec.Vec.new] using hidMem
      obtain ⟨out, hout, houtVal⟩ := lower_rt_push_all_nil_spec dsts.deref
      exact ⟨out, by simp only [lower_rt.instr_defs]; exact hout, houtVal.symm ▸ hidS⟩
    | Prim dsts _ _ _ =>
      simp only [opt.ir.instr_defs] at hds
      have hval := opt_ir_push_all_val hds
      rw [hval] at hidMem
      have hidS : id ∈ dsts.deref.val := by simpa [alloc.vec.Vec.new] using hidMem
      obtain ⟨out, hout, houtVal⟩ := lower_rt_push_all_nil_spec dsts.deref
      exact ⟨out, by simp only [lower_rt.instr_defs]; exact hout, houtVal.symm ▸ hidS⟩
    | _ =>
      exact ⟨ds, by simpa only [lower_rt.instr_defs, opt.ir.instr_defs] using hds, hidMem⟩
  · cases hd

/-- Production `mach.validate_regalloc_w` directly guarantees that EVERY `d ∈ defsOf blk.instrs[k]`
(in EVERY block `blk` of `f`) has an in-range `ValId` and a valid `witnessLoc w d` — enabling
`PhysInstrExecData.locEq` to be constructed directly from `cfg.hval`! -/
theorem validate_regalloc_w_defsOf_have_witnessLoc
    {f : ssa.SsaFunction} {live : lower_rt.Liveness} {webs : lower_rt.BsWebs}
    {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (hval : mach.validate_regalloc_w f live webs t w = ok (.Ok locs))
    {b : Nat} {blk : ssa.SsaBlock} (hblk : f.blocks.val[b]? = some blk)
    {k : Nat} (hk : k < blk.instrs.val.length) {d : Nat}
    (hd : d ∈ defsOf (blk.instrs.val[k]'hk)) :
    d < f.val_types.val.length ∧ ∃ l, witnessLoc w d = some l := by
  obtain ⟨id, rfl, hdef⟩ := defsOf_implies_machLower_defines hd
  exact (validate_regalloc_w_defs_have_witnessLoc hval hblk).2 k hk id hdef

/-- Production `mach.validate_regalloc_w` directly guarantees that EVERY block `b < f.blocks.val.length`
has a valid `lower_rt.Liveness.live_in live b = ok incoming` slice and that EVERY `id ∈ incoming.val`
is in-range (`id.val < f.val_types.val.length`) with a valid `witnessLoc w id.val`! -/
theorem validate_regalloc_w_live_in_sound
    {f : ssa.SsaFunction} {live : lower_rt.Liveness} {webs : lower_rt.BsWebs}
    {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (hval : mach.validate_regalloc_w f live webs t w = ok (.Ok locs))
    {b : Usize} (hb : b.val < f.blocks.val.length) :
    ∃ incoming, lower_rt.Liveness.live_in live b = ok incoming ∧
      ∀ id ∈ incoming.val, id.val < f.val_types.val.length ∧ ∃ l, witnessLoc w id.val = some l := by
  obtain ⟨_, _, hlocsLen, hlocsMap, _⟩ := validate_regalloc_w_implies_check_assignments_mach hval
  obtain ⟨_, _, _, _, _, hblocks⟩ := MachLowerInterference.validate_regalloc_w_sound hval
  obtain ⟨body, _, onEntry, _, _, hin, hnoninterf, _⟩ := hblocks b hb
  refine ⟨onEntry, hin, fun id hid => ?_⟩
  obtain ⟨loc, hloc⟩ := hnoninterf.1 id (List.mem_append_left _ hid)
  have hlt : id.val < f.val_types.val.length := by
    have h := (List.getElem?_eq_some_iff.mp hloc).1
    omega
  rw [hlocsMap id.val hlt] at hloc
  exact ⟨hlt, loc, Option.some.inj hloc⟩

/-- Lightweight runtime value payload for executing one SSA instruction on `PhysMach` —
carries ONLY the produced `UInt64` values and call clobbers, with **ZERO `witnessLoc` / `locEq`
proof obligations** (derived automatically from `mach.validate_regalloc_w` via
`PhysInstrValues.toExecData`). -/
structure PhysInstrValues (ins : ssa.SsaInstr) where
  defVals : List UInt64
  lenEq : defVals.length = (defsOf ins).length
  callClobberGpr : Nat → UInt64
  callClobberFpr : Nat → UInt64

/-- Constructively upgrades `PhysInstrValues` to `PhysInstrExecData`, discharging `locEq`
directly from production `mach.validate_regalloc_w` via `validate_regalloc_w_defsOf_have_witnessLoc`. -/
noncomputable def PhysInstrValues.toExecData
    {f : ssa.SsaFunction} {live : lower_rt.Liveness} {webs : lower_rt.BsWebs}
    {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (hval : mach.validate_regalloc_w f live webs t w = ok (.Ok locs))
    {b : Nat} {blk : ssa.SsaBlock} (hblk : f.blocks.val[b]? = some blk)
    {k : Nat} (hk : k < blk.instrs.val.length)
    (v : PhysInstrValues (blk.instrs.val[k]'hk)) :
    PhysInstrExecData w (blk.instrs.val[k]'hk) where
  defWrites := ((defsOf (blk.instrs.val[k]'hk)).zip v.defVals).map fun p =>
    (p.1, (witnessLoc w p.1).getD (.Reg 0#u8), p.2)
  lenEq := by simp [List.length_map, List.length_zip, v.lenEq]
  idEq := fun j hj => by
    simp [List.getElem_map, List.getElem_zip]
  locEq := fun j hj => by
    have hjD : j < (defsOf (blk.instrs.val[k]'hk)).length := by
      simpa [List.length_map, List.length_zip, v.lenEq] using hj
    have hdMem : (defsOf (blk.instrs.val[k]'hk))[j]'hjD ∈ defsOf (blk.instrs.val[k]'hk) :=
      List.getElem_mem hjD
    obtain ⟨_, l, hl⟩ := validate_regalloc_w_defsOf_have_witnessLoc hval hblk hk hdMem
    simp [List.getElem_map, List.getElem_zip, hl]
  callClobberGpr := v.callClobberGpr
  callClobberFpr := v.callClobberFpr

private theorem physMach_lift_cfg_block_bridge
    {vt : List ssa.ValType} {w : witness.FuncRegAllocWitness} {t : Target}
    (hall : ∀ k < w.assignments.val.length, MachAssignOK vt w t k)
    {blk : ssa.SsaBlock} {callsBlk : List Bool}
    {live_in : Slice opt.util.BitSet} {bIdx : Nat} (hbIn : bIdx < live_in.val.length)
    {succ : alloc.vec.Vec ssa.BlockId} {tu : alloc.vec.Vec ssa.ValId}
    (hcfg :
      ∀ (paramWrites : List (Nat × witness.PhysLoc × UInt64))
        (hPLen : paramWrites.length = blk.params.val.length),
        (∀ k (hk : k < paramWrites.length),
          paramWrites[k].1 = (blk.params.val[k]'(hPLen ▸ hk)).val) →
        (∀ k (hk : k < paramWrites.length),
          witnessLoc w paramWrites[k].1 = some paramWrites[k].2.1) →
        ∀ (stepData : ∀ k (hk : k < blk.instrs.val.length), InstrExecData UInt64 w blk.instrs.val[k])
        (ssaEnv : SsaEnv UInt64) (machEnv : MachEnv UInt64),
        EnvAgreement w (bmem live_in.val[bIdx]) ssaEnv machEnv →
        let ssa0 := ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2)))
        let m0 := machEnv.writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))
        let stEnd := execPrefix blk callsBlk stepData ssa0 m0 blk.instrs.val.length le_rfl
        (∀ k (hk : k < blk.instrs.val.length),
          let st := execPrefix blk callsBlk stepData ssa0 m0 k (Nat.le_of_lt hk)
          (∀ u ∈ usesOf blk.instrs.val[k],
            ∃ l, witnessLoc w u = some l ∧ st.2.read l = st.1 u) ∧
          (∀ tgt, sideOf blk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < live_in.val.length),
            let stNext := execPrefix blk callsBlk stepData ssa0 m0 (k + 1) hk
            ∀ x, x < vt.length → bmem live_in.val[tgt.val] x = true →
              x ∉ defsOf blk.instrs.val[k] →
              ∃ l, witnessLoc w x = some l ∧ stNext.2.read l = st.1 x)) ∧
        (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ stEnd.2.read l = stEnd.1 u) ∧
        (∀ s ∈ succ.val, ∀ hs : s.val < live_in.val.length,
          EnvAgreement w (bmem live_in.val[s.val]) stEnd.1 stEnd.2)) :
    PhysMachBlockSound vt w blk callsBlk live_in bIdx hbIn succ tu := by
  intro paramWrites hPLen hPId hPLoc stepData ssaEnv m hagPhys
  have hagEnv : EnvAgreement w (bmem live_in.val[bIdx]) ssaEnv (physMachToMachEnv m) :=
    (physMachAgreement_iff_envAgreement hall).mp hagPhys
  have hm0 : physMachToMachEnv
      (physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) =
      (physMachToMachEnv m).writeMany (paramWrites.map (fun p => (p.2.1, p.2.2))) := by
    refine physMachToMachEnv_writeMany hall m paramWrites (fun p hp => ?_)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact hPLoc k hk
  have hcfg' := hcfg paramWrites hPLen hPId hPLoc
    (fun i hi => (stepData i hi).toInstrExecData) ssaEnv (physMachToMachEnv m) hagEnv
  have hprefEq : ∀ k (hk : k ≤ blk.instrs.val.length),
      let stP := physMachExecPrefix blk callsBlk stepData
        (ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))))
        (physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) k hk
      let stE := execPrefix blk callsBlk
        (fun i hi => (stepData i hi).toInstrExecData)
        (ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))))
        ((physMachToMachEnv m).writeMany (paramWrites.map (fun p => (p.2.1, p.2.2)))) k hk
      stP.1 = stE.1 ∧ physMachToMachEnv stP.2 = stE.2 := by
    intro k hk
    have h := physMachToMachEnv_execPrefix hall blk callsBlk stepData
      (ssaWriteMany ssaEnv (paramWrites.map (fun p => (p.1, p.2.2))))
      (physMachWriteMany m (paramWrites.map (fun p => (physLocToMachLoc p.2.1, p.2.2)))) k hk
    rw [hm0] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨hInstrs, hTerm, hSuccs⟩ := hcfg'
  refine ⟨fun k hk => ?_, fun u hu => ?_, fun s hsMem hs => ?_⟩
  · obtain ⟨hUses, hSide⟩ := hInstrs k hk
    obtain ⟨h1, h2⟩ := hprefEq k (Nat.le_of_lt hk)
    obtain ⟨_, h2Next⟩ := hprefEq (k + 1) hk
    refine ⟨fun u hu => ?_, fun tgt htgt htgtLt x hxLt hxLive hxNotDef => ?_⟩
    · obtain ⟨l, hl, hread⟩ := hUses u hu
      have hok := (witnessLoc_machLocOK hall hl).2
      refine ⟨l, hl, ?_⟩
      rw [← physMachToMachEnv_read _ hok, h2, h1]; exact hread
    · obtain ⟨l, hl, hread⟩ := hSide tgt htgt htgtLt x hxLt hxLive hxNotDef
      have hok := (witnessLoc_machLocOK hall hl).2
      refine ⟨l, hl, ?_⟩
      rw [← physMachToMachEnv_read _ hok, h2Next, h1]; exact hread
  · obtain ⟨l, hl, hread⟩ := hTerm u hu
    obtain ⟨h1, h2⟩ := hprefEq blk.instrs.val.length le_rfl
    have hok := (witnessLoc_machLocOK hall hl).2
    refine ⟨l, hl, ?_⟩
    rw [← physMachToMachEnv_read _ hok, h2, h1]; exact hread
  · obtain ⟨h1, h2⟩ := hprefEq blk.instrs.val.length le_rfl
    have hagE := hSuccs s hsMem hs
    rw [← h1, ← h2] at hagE
    exact (physMachAgreement_iff_envAgreement hall).mpr hagE

/-! ## Section 2: Multi-Step Cross-Block CFG Induction (`PhysMachRegAlloc` × `MachLowerLiveness`) -/

/-- Tightened static verification certificate for a function validated by production
`mach.validate_regalloc_w` together with `opt.regcheck` CFG liveness/interference checks.
Notice what is **NOT** assumed here (all derived directly from `hval`):
- `opt.regcheck.check_assignments_mach = ok ASSIGN_OK` (via `validate_regalloc_w_implies_check_assignments_mach`);
- `(loc, is_spill)` and `opt.regcheck.build_loc_tables = ok (loc, is_spill)` (P3-B eliminated);
- `opt.cfg.def_sites`, `rpo_index`, `NoMulti`, and `opt.regcheck.missing_location = ok false`
  (discharged directly for all blocks by `validate_regalloc_w_defs_have_witnessLoc`);
- `calls` is explicitly bound by `hcallsAlign` to production `opt.ir.is_call_like_w state.f state.webs ins`
  (definitionally `lower_rt.instr_forces_spill_w state.f state.webs ins`), preventing a trivial
  all-`false` `calls` matrix from bypassing `physMachClobberRegs` (P2-A closed). -/
structure ValidatedPhysCfg (state : mach.Sel) (live : lower_rt.Liveness)
    (w : witness.FuncRegAllocWitness) (regs : mach.MoveRegs) where
  nlocs : Usize
  live_in : Slice opt.util.BitSet
  rpo : Slice U32
  calls : Slice (alloc.vec.Vec Bool)
  hll : state.f.val_types.val.length ≤ U32.max
  hval : mach.validate_regalloc_w state.f live state.webs state.target w = ok (.Ok state.locs)
  hregInfo : mach.reg_info state.target = ok state.ri
  hregsRun : mach.MoveRegs.new state.ri = ok regs
  hpost : opt.regcheck.liveness_is_postfix state.f live_in rpo = ok true
  hinterf : ∀ loc is_spill,
    opt.regcheck.build_loc_tables state.f.val_types.len w = ok (loc, is_spill) →
    opt.regcheck.check_interference state.f nlocs loc.deref is_spill.deref live_in rpo calls = ok 0#u8
  /-- Explicit binding of `calls[b][k]` to production `opt.ir.is_call_like_w state.f state.webs ins`
  (which is definitionally `lower_rt.instr_forces_spill_w state.f state.webs ins`). -/
  hcallsAlign : ∀ (b : Nat) (hb : b < state.f.blocks.val.length) (hc : b < calls.val.length),
    (calls.val[b]'hc).val.length = (state.f.blocks.val[b]'hb).instrs.val.length ∧
    ∀ (k : Nat) (hk : k < (state.f.blocks.val[b]'hb).instrs.val.length) (c : Bool),
      (calls.val[b]'hc).val[k]? = some c →
      opt.ir.is_call_like_w state.f state.webs ((state.f.blocks.val[b]'hb).instrs.val[k]'hk) = ok c
  /-- Alignment between `opt.regcheck`'s bitset `live_in[b]` and `lower_rt.Liveness.live_in live b`
  (in-range validity of every `id ∈ incoming.val` is derived directly from `hval` via
  `validate_regalloc_w_live_in_sound`). -/
  hliveInAlign : ∀ (b : Usize) (hbIn : b.val < live_in.val.length) (incoming : Slice ssa.ValId),
    lower_rt.Liveness.live_in live b = ok incoming →
    ∀ v, bmem live_in.val[b.val] v = true ↔ ∃ id ∈ incoming.val, id.val = v

/-- Per-block execution payload & post-block parallel-move edge transition on real `PhysMach`.
Notice `PhysInstrExecData.locEq`, `srcIncoming`/`destIncoming` liveness slices, and `args` range
bounds are **NOT** assumed here — they are derived automatically from `cfg.hval`
(`validate_regalloc_w_defsOf_have_witnessLoc`, `validate_regalloc_w_live_in_sound`) and
`EdgeMoveLocations`! -/
structure CfgBlockEdgeData {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    (cfg : ValidatedPhysCfg state live w regs)
    (srcIdx destIdx : Usize) where
  srcRpo : Nat
  hsrcRpo : srcRpo < cfg.rpo.val.length
  hsrcEq : cfg.rpo.val[srcRpo].val = srcIdx.val
  srcBlk : ssa.SsaBlock
  destBlk : ssa.SsaBlock
  hsrcBlk : state.f.blocks.val[srcIdx.val]? = some srcBlk
  hdestBlk : state.f.blocks.val[destIdx.val]? = some destBlk
  hdestLiveInLt : destIdx.val < cfg.live_in.val.length
  stepVals : ∀ k (hk : k < srcBlk.instrs.val.length), PhysInstrValues (srcBlk.instrs.val[k]'hk)
  args : List ssa.ValId
  /-- Edge destination is a CFG successor of `srcBlk.term`, and edge `args` are in `term_uses`. -/
  hedgeSucc : ∀ succ, opt.ir.term_succs srcBlk.term (alloc.vec.Vec.new ssa.BlockId) = ok succ →
    ∃ s ∈ succ.val, s.val = destIdx.val
  hedgeArgs : ∀ tu, opt.ir.term_uses srcBlk.term (alloc.vec.Vec.new ssa.ValId) = ok tu →
    ∀ id ∈ args, id.val ∈ dsN tu
  /-- Real `mach.parallel_move` edge emission & machine move-state projection at `srcBlk` exit. -/
  nextState : mach.Sel
  srcs : Slice mach.MLoc
  dsts : Slice mach.MLoc
  sources : EdgeMoveLocations state.locs args srcs.val
  destinations : EdgeMoveLocations state.locs destBlk.params.val dsts.val
  base : MoveBases
  mExit : MState
  frame : PhysMach
  layout : BatchLayout regs base srcs.val dsts.val
  bases : MoveBaseAgreement regs base mExit
  hparMove : mach.parallel_move state srcs dsts = ok nextState

/-- Derived `lower_rt.Liveness.live_in live srcIdx` slice, discharged directly from `cfg.hval`. -/
noncomputable def CfgBlockEdgeData.srcIncoming {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    {cfg : ValidatedPhysCfg state live w regs} {srcIdx destIdx : Usize}
    (d : CfgBlockEdgeData cfg srcIdx destIdx) : Slice ssa.ValId :=
  (validate_regalloc_w_live_in_sound cfg.hval (List.getElem?_eq_some_iff.mp d.hsrcBlk).1).choose

theorem CfgBlockEdgeData.hsrcIncoming {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    {cfg : ValidatedPhysCfg state live w regs} {srcIdx destIdx : Usize}
    (d : CfgBlockEdgeData cfg srcIdx destIdx) :
    lower_rt.Liveness.live_in live srcIdx = ok d.srcIncoming :=
  (validate_regalloc_w_live_in_sound cfg.hval (List.getElem?_eq_some_iff.mp d.hsrcBlk).1).choose_spec.1

theorem CfgBlockEdgeData.hsrcIncomingInRange {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    {cfg : ValidatedPhysCfg state live w regs} {srcIdx destIdx : Usize}
    (d : CfgBlockEdgeData cfg srcIdx destIdx) :
    ∀ id ∈ d.srcIncoming.val, id.val < state.f.val_types.val.length := fun id hid =>
  ((validate_regalloc_w_live_in_sound cfg.hval (List.getElem?_eq_some_iff.mp d.hsrcBlk).1).choose_spec.2
    id hid).1

/-- Derived `lower_rt.Liveness.live_in live destIdx` slice, discharged directly from `cfg.hval`. -/
noncomputable def CfgBlockEdgeData.destIncoming {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    {cfg : ValidatedPhysCfg state live w regs} {srcIdx destIdx : Usize}
    (d : CfgBlockEdgeData cfg srcIdx destIdx) : Slice ssa.ValId :=
  (validate_regalloc_w_live_in_sound cfg.hval (List.getElem?_eq_some_iff.mp d.hdestBlk).1).choose

theorem CfgBlockEdgeData.hdestIncoming {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    {cfg : ValidatedPhysCfg state live w regs} {srcIdx destIdx : Usize}
    (d : CfgBlockEdgeData cfg srcIdx destIdx) :
    lower_rt.Liveness.live_in live destIdx = ok d.destIncoming :=
  (validate_regalloc_w_live_in_sound cfg.hval (List.getElem?_eq_some_iff.mp d.hdestBlk).1).choose_spec.1

theorem CfgBlockEdgeData.hdestIncomingInRange {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    {cfg : ValidatedPhysCfg state live w regs} {srcIdx destIdx : Usize}
    (d : CfgBlockEdgeData cfg srcIdx destIdx) :
    ∀ id ∈ d.destIncoming.val, id.val < state.f.val_types.val.length := fun id hid =>
  ((validate_regalloc_w_live_in_sound cfg.hval (List.getElem?_eq_some_iff.mp d.hdestBlk).1).choose_spec.2
    id hid).1

/-- Derived `PhysInstrExecData` for every instruction in `d.srcBlk`, discharging `locEq`
directly from production `mach.validate_regalloc_w` (`cfg.hval`). -/
noncomputable def CfgBlockEdgeData.stepData {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    {cfg : ValidatedPhysCfg state live w regs} {srcIdx destIdx : Usize}
    (d : CfgBlockEdgeData cfg srcIdx destIdx)
    (k : Nat) (hk : k < d.srcBlk.instrs.val.length) :
    PhysInstrExecData w (d.srcBlk.instrs.val[k]'hk) :=
  (d.stepVals k hk).toExecData cfg.hval d.hsrcBlk hk

/-- Runtime soundness assertions for executing one CFG block `srcIdx` + its `parallel_move`
edge to `destIdx` directly on real `Spec.Mach.PhysMach`, with clobber flags provably bound
to production `opt.ir.is_call_like_w` (`lower_rt.instr_forces_spill_w`). -/
def CfgBlockStepSound {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    (cfg : ValidatedPhysCfg state live w regs)
    {srcIdx destIdx : Usize} (d : CfgBlockEdgeData cfg srcIdx destIdx)
    (env0 : SsaEnv UInt64) (m0 : PhysMach)
    (envNext : SsaEnv UInt64) (mNext : PhysMach) : Prop :=
  ∃ (hc : srcIdx.val < cfg.calls.val.length)
    (succ : alloc.vec.Vec ssa.BlockId) (tu : alloc.vec.Vec ssa.ValId)
    (words : List UInt64),
    let stEnd := physMachExecPrefix d.srcBlk (cfg.calls.val[srcIdx.val]).val d.stepData env0 m0
      d.srcBlk.instrs.val.length le_rfl
    let start := if state.in_cold then state.cold else state.ops
    let finish := if state.in_cold then d.nextState.cold else d.nextState.ops
    -- Clobber flags match production `opt.ir.is_call_like_w` (= `lower_rt.instr_forces_spill_w`):
    (cfg.calls.val[srcIdx.val]'hc).val.length = d.srcBlk.instrs.val.length ∧
    (∀ k (hk : k < d.srcBlk.instrs.val.length) (c : Bool),
      (cfg.calls.val[srcIdx.val]'hc).val[k]? = some c →
      opt.ir.is_call_like_w state.f state.webs (d.srcBlk.instrs.val[k]'hk) = ok c) ∧
    opt.ir.term_succs d.srcBlk.term (alloc.vec.Vec.new ssa.BlockId) = ok succ ∧
    opt.ir.term_uses d.srcBlk.term (alloc.vec.Vec.new ssa.ValId) = ok tu ∧
    -- Every instruction operand read & side-exit in `srcBlk` matches `ssaEnv`:
    (∀ k (hk : k < d.srcBlk.instrs.val.length),
      let st := physMachExecPrefix d.srcBlk (cfg.calls.val[srcIdx.val]).val d.stepData env0 m0 k (Nat.le_of_lt hk)
      (∀ u ∈ usesOf d.srcBlk.instrs.val[k],
        ∃ l, witnessLoc w u = some l ∧ some (st.2.read (physLocToMachLoc l)) = st.1 u) ∧
      (∀ tgt, sideOf d.srcBlk.instrs.val[k] = some tgt → ∀ (htgtLt : tgt.val < cfg.live_in.val.length),
        let stNext := physMachExecPrefix d.srcBlk (cfg.calls.val[srcIdx.val]).val d.stepData env0 m0 (k + 1) hk
        ∀ x, x < state.f.val_types.val.length → bmem cfg.live_in.val[tgt.val] x = true →
          x ∉ defsOf d.srcBlk.instrs.val[k] →
          ∃ l, witnessLoc w x = some l ∧ some (stNext.2.read (physLocToMachLoc l)) = st.1 x)) ∧
    -- Every terminator operand read matches `ssaEnv`:
    (∀ u ∈ dsN tu, ∃ l, witnessLoc w u = some l ∧ some (stEnd.2.read (physLocToMachLoc l)) = stEnd.1 u) ∧
    -- Parallel-move edge execution yields `(envNext, mNext)` satisfying `PhysLive` at `destIdx` entry:
    d.args.map (fun id => stEnd.1 id.val) = words.map some ∧
    envNext = ssaWriteMany stEnd.1 ((d.destBlk.params.val.map (·.val)).zip words) ∧
    mNext = physMachOfMoveState d.frame d.base (applyMoveOps d.mExit (finish.val.drop start.val.length)) ∧
    PhysLive state.locs (d.destIncoming.val ++ d.destBlk.params.val) envNext mNext

/-- **Single-Step Cross-Block CFG + `parallel_move` Soundness on Real `PhysMach`:**
Composes `regcheck_cfg_sound_of_tab` (with `check_assignments_mach`, `build_loc_tables`, and
block-definition locations all discharged directly from `mach.validate_regalloc_w`) and
`MachLowerLiveness.validated_parallel_move_edge`. -/
theorem physMach_cfg_step_sound
    {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    (cfg : ValidatedPhysCfg state live w regs)
    {srcIdx destIdx : Usize} (d : CfgBlockEdgeData cfg srcIdx destIdx)
    {env0 : SsaEnv UInt64} {m0 : PhysMach}
    (hEntryLive : PhysLive state.locs (d.srcIncoming.val ++ d.srcBlk.params.val) env0 m0)
    (hExitState : ∀ (hc : srcIdx.val < cfg.calls.val.length),
      (physMachExecPrefix d.srcBlk (cfg.calls.val[srcIdx.val]).val d.stepData env0 m0
        d.srcBlk.instrs.val.length le_rfl).2 = physMachOfMoveState d.frame d.base d.mExit) :
    ∃ envNext mNext, CfgBlockStepSound cfg d env0 m0 envNext mNext := by
  obtain ⟨_, hall, hlocsLen, hlocsMap, loc, is_spill, htabs, hlocLen, _, hagrees⟩ :=
    validate_regalloc_w_implies_check_assignments_mach cfg.hval
  have hsrcLt : srcIdx.val < state.f.blocks.val.length := (List.getElem?_eq_some_iff.mp d.hsrcBlk).1
  have hsrcBlkEq : state.f.blocks.val[srcIdx.val]'hsrcLt = d.srcBlk :=
    Option.some.inj ((List.getElem?_eq_getElem hsrcLt).symm.trans d.hsrcBlk)
  have hinterf := cfg.hinterf loc is_spill htabs
  have hlocLen' : loc.deref.val.length ≤ U32.max := by
    simpa [BeamcProofs.Ssa.deref_val, hlocLen, hlocsLen] using cfg.hll
  have htab' : LocTableAgrees w loc.deref.val is_spill.deref.val := by
    simpa [BeamcProofs.Ssa.deref_val] using hagrees
  obtain ⟨hb, hc, hbIn, succ, tu, hsucc, htu, hcfg⟩ :=
    regcheck_cfg_sound_of_tab (Val := UInt64) (fun _ _ hl => (witnessLoc_machLocOK hall hl).1)
      htab' cfg.hpost hlocLen' (Nat.le_succ_of_le cfg.hll) hinterf d.hsrcRpo
  have hblkSound := physMach_lift_cfg_block_bridge hall hbIn hcfg
  have hc' : srcIdx.val < cfg.calls.val.length := d.hsrcEq ▸ hc
  have hbIn' : srcIdx.val < cfg.live_in.val.length := d.hsrcEq ▸ hbIn
  have hcallsSrc : (cfg.calls.val[srcIdx.val]'hc').val.length = d.srcBlk.instrs.val.length ∧
      ∀ k (hk : k < d.srcBlk.instrs.val.length) (c : Bool),
        (cfg.calls.val[srcIdx.val]'hc').val[k]? = some c →
        opt.ir.is_call_like_w state.f state.webs (d.srcBlk.instrs.val[k]'hk) = ok c := by
    have hca := cfg.hcallsAlign srcIdx.val hsrcLt hc'
    simpa only [hsrcBlkEq] using hca
  have hsucc' : opt.ir.term_succs d.srcBlk.term (alloc.vec.Vec.new ssa.BlockId) = ok succ := by
    simpa only [d.hsrcEq, hsrcBlkEq] using hsucc
  have htu' : opt.ir.term_uses d.srcBlk.term (alloc.vec.Vec.new ssa.ValId) = ok tu := by
    simpa only [d.hsrcEq, hsrcBlkEq] using htu
  have hsrcParamsIn := (validate_regalloc_w_defs_have_witnessLoc cfg.hval d.hsrcBlk).1
  have hparamLive : ∀ id ∈ d.srcBlk.params.val,
      ∃ l, witnessLoc w id.val = some l ∧ some (m0.read (physLocToMachLoc l)) = env0 id.val := by
    intro id hid
    obtain ⟨l, hl, hread⟩ := hEntryLive id (List.mem_append_right _ hid)
    have hlt := (hsrcParamsIn id hid).1
    rw [hlocsMap id.val hlt] at hl
    exact ⟨l, Option.some.inj hl, hread⟩
  let pw : List (Nat × witness.PhysLoc × UInt64) :=
    d.srcBlk.params.val.map fun p =>
      match witnessLoc w p.val with
      | some l => (p.val, l, m0.read (physLocToMachLoc l))
      | none => (p.val, .Reg 0#u8, 0)
  have hpwLen : pw.length = d.srcBlk.params.val.length := List.length_map ..
  have hpwId : ∀ k (hk : k < pw.length), pw[k].1 = (d.srcBlk.params.val[k]'(hpwLen ▸ hk)).val := by
    intro k hk
    simp only [pw, List.getElem_map]
    cases witnessLoc w (d.srcBlk.params.val[k]'(hpwLen ▸ hk)).val <;> rfl
  have hpwLoc : ∀ k (hk : k < pw.length), witnessLoc w pw[k].1 = some pw[k].2.1 := by
    intro k hk
    have hk' : k < d.srcBlk.params.val.length := hpwLen ▸ hk
    obtain ⟨l, hl, _⟩ := hparamLive (d.srcBlk.params.val[k]'hk') (List.getElem_mem hk')
    simp only [pw, List.getElem_map, hl]
  have hssa0Eq : ssaWriteMany env0 (pw.map (fun p => (p.1, p.2.2))) = env0 := by
    have hnoop : ∀ (ps : List ssa.ValId) (e : SsaEnv UInt64),
        (∀ p ∈ ps, ∃ l, witnessLoc w p.val = some l ∧ some (m0.read (physLocToMachLoc l)) = e p.val) →
        ssaWriteMany e ((ps.map fun p =>
          match witnessLoc w p.val with
          | some l => (p.val, l, m0.read (physLocToMachLoc l))
          | none => (p.val, .Reg 0#u8, 0)).map (fun p => (p.1, p.2.2))) = e := by
      intro ps
      induction ps with
      | nil => intro e _; rfl
      | cons p ps ih =>
        intro e he
        obtain ⟨l, hl, hread⟩ := he p List.mem_cons_self
        simp only [List.map_cons, hl, ssaWriteMany]
        have hstepEq : ssaWrite e p.val (m0.read (physLocToMachLoc l)) = e := by
          funext x
          unfold ssaWrite
          by_cases hx : x = p.val
          · subst hx; simpa using hread
          · simp [hx]
        rw [hstepEq]
        exact ih e (fun q hq => he q (List.mem_cons_of_mem _ hq))
    exact hnoop d.srcBlk.params.val env0 hparamLive
  have hm0Eq : physMachWriteMany m0 (pw.map (fun p => (physLocToMachLoc p.2.1, p.2.2))) = m0 := by
    have hwriteSelf : ∀ (m : PhysMach) (l : Loc), physMachWriteLoc m l (m.read l) = m := by
      intro m l
      cases l with
      | gpr r =>
        cases m; simp only [physMachWriteLoc, PhysMach.read]
        congr 1; funext x; by_cases hx : x = r <;> simp [hx]
      | fpr r =>
        cases m; simp only [physMachWriteLoc, PhysMach.read]
        congr 1; funext x; by_cases hx : x = r <;> simp [hx]
      | slot s =>
        cases m; simp only [physMachWriteLoc, PhysMach.read]
        congr 1; funext x; by_cases hx : x = s <;> simp [hx]
    have hnoopM : ∀ (ps : List ssa.ValId),
        (∀ p ∈ ps, ∃ l, witnessLoc w p.val = some l) →
        physMachWriteMany m0 ((ps.map fun p =>
          match witnessLoc w p.val with
          | some l => (p.val, l, m0.read (physLocToMachLoc l))
          | none => (p.val, .Reg 0#u8, 0)).map (fun p => (physLocToMachLoc p.2.1, p.2.2))) = m0 := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p ps ih =>
        intro hp
        obtain ⟨l, hl⟩ := hp p List.mem_cons_self
        simp only [List.map_cons, hl, physMachWriteMany]
        rw [hwriteSelf m0 (physLocToMachLoc l)]
        exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    exact hnoopM d.srcBlk.params.val (fun p hp => let ⟨l, hl, _⟩ := hparamLive p hp; ⟨l, hl⟩)
  have hsrcAlign := cfg.hliveInAlign srcIdx hbIn' d.srcIncoming d.hsrcIncoming
  have hEntryAg : PhysMachAgreement w (bmem cfg.live_in.val[srcIdx.val]) env0 m0 :=
    (physLive_iff_physMachAgreement hall hlocsMap hsrcAlign d.hsrcIncomingInRange).mp
      (fun id hid => hEntryLive id (List.mem_append_left _ hid))
  have hblkSound' : PhysMachBlockSound state.f.val_types.val w d.srcBlk
      (cfg.calls.val[srcIdx.val]).val cfg.live_in srcIdx.val hbIn' succ tu := by
    simpa only [d.hsrcEq, hsrcBlkEq] using hblkSound
  have hrun := hblkSound' pw hpwLen hpwId hpwLoc d.stepData env0 m0 hEntryAg
  rw [hssa0Eq, hm0Eq] at hrun
  obtain ⟨hInstrs, hTerm, hSuccs⟩ := hrun
  set stEnd := physMachExecPrefix d.srcBlk (cfg.calls.val[srcIdx.val]).val d.stepData env0 m0
    d.srcBlk.instrs.val.length le_rfl
  obtain ⟨sSucc, hsSuccMem, hsSuccEq⟩ := d.hedgeSucc succ hsucc'
  have hsSuccLt : sSucc.val < cfg.live_in.val.length := hsSuccEq.symm ▸ d.hdestLiveInLt
  have hDestAg : PhysMachAgreement w (bmem (cfg.live_in.val[destIdx.val]'d.hdestLiveInLt)) stEnd.1 stEnd.2 := by
    have h := hSuccs sSucc hsSuccMem hsSuccLt
    simpa only [hsSuccEq] using h
  have hdestAlign := cfg.hliveInAlign destIdx d.hdestLiveInLt d.destIncoming d.hdestIncoming
  have hDestIncomingLive : PhysLive state.locs d.destIncoming.val stEnd.1 stEnd.2 :=
    (physLive_iff_physMachAgreement hall hlocsMap hdestAlign d.hdestIncomingInRange).mpr hDestAg
  have hArgsLive : PhysLive state.locs d.args stEnd.1 stEnd.2 := by
    intro id hid
    obtain ⟨idx, hidxLt, rfl⟩ := List.getElem_of_mem hid
    obtain ⟨_, hlocSrc, _⟩ := d.sources.atRow idx (d.args[idx]'hidxLt) (List.getElem?_eq_getElem hidxLt)
    have hargLt : (d.args[idx]'hidxLt).val < state.f.val_types.val.length := by
      have h := (List.getElem?_eq_some_iff.mp hlocSrc).1
      omega
    have hmemTu := d.hedgeArgs tu htu' (d.args[idx]'hidxLt) hid
    obtain ⟨l, hwl, hread⟩ := hTerm (d.args[idx]'hidxLt).val hmemTu
    refine ⟨l, ?_, hread⟩
    rw [hlocsMap (d.args[idx]'hidxLt).val hargLt, hwl]
  have hExitLive : PhysLive state.locs (d.args ++ d.destIncoming.val) stEnd.1
      (physMachOfMoveState d.frame d.base d.mExit) := by
    rw [← hExitState hc']
    intro id hid
    rcases List.mem_append.mp hid with h1 | h2
    · exact hArgsLive id h1
    · exact hDestIncomingLive id h2
  -- Apply `MachLowerLiveness.validated_parallel_move_edge`!
  obtain ⟨words, hwords, hDestLive⟩ :=
    validated_parallel_move_edge cfg.hval cfg.hregInfo cfg.hregsRun d.hdestBlk d.hdestIncoming
      d.sources d.destinations d.frame d.layout d.bases d.hparMove hExitLive
  exact ⟨_, _, hc', succ, tu, words, hcallsSrc.1, hcallsSrc.2, hsucc', htu', hInstrs, hTerm,
    hwords, rfl, rfl, hDestLive⟩

/-- Arbitrary finite-length cross-block CFG execution trace on real `Spec.Mach.PhysMach`,
carrying per-block execution + `mach.parallel_move` edge transitions. -/
inductive CfgTrace {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    (cfg : ValidatedPhysCfg state live w regs) :
    Usize → SsaEnv UInt64 → PhysMach → Usize → SsaEnv UInt64 → PhysMach → Type where
  | nil (b : Usize) (env : SsaEnv UInt64) (m : PhysMach) :
      CfgTrace cfg b env m b env m
  | cons {b mid fin : Usize} {env0 env1 env2 : SsaEnv UInt64} {m0 m1 m2 : PhysMach}
      (edge : CfgBlockEdgeData cfg b mid)
      (hExitState : ∀ (hc : b.val < cfg.calls.val.length),
        (physMachExecPrefix edge.srcBlk (cfg.calls.val[b.val]).val edge.stepData env0 m0
          edge.srcBlk.instrs.val.length le_rfl).2 = physMachOfMoveState edge.frame edge.base edge.mExit)
      (hStep : CfgBlockStepSound cfg edge env0 m0 env1 m1)
      (rest : CfgTrace cfg mid env1 m1 fin env2 m2) :
      CfgTrace cfg b env0 m0 fin env2 m2

/-- **Flagship P2-2 Multi-Step Cross-Block CFG Trace Refinement Theorem (`PhysMach`):**
By induction over an arbitrary finite cross-block CFG path `b₀ → b₁ → … → bₙ`:
starting from `PhysLive` at block `b₀`'s entry `(incoming ++ params)`, EVERY block along
the path can be executed via `physMachExecPrefix` + `mach.parallel_move` with:
1. Every instruction operand read, every `sideOf` side-exit, and every terminator operand
   read in every block matching `ssaEnv` on real `Spec.Mach.PhysMach`;
2. Every `parallel_move` edge preserving `PhysLive` into the successor block's entry
   `(incoming ++ params)`;
3. Final state `(envEnd, mEnd)` satisfying `PhysLive` at the final block `bₙ`'s entry! -/
theorem physMach_cfg_trace_sound
    {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    (cfg : ValidatedPhysCfg state live w regs)
    {b0 bEnd : Usize} {env0 envEnd : SsaEnv UInt64} {m0 mEnd : PhysMach}
    (tr : CfgTrace cfg b0 env0 m0 bEnd envEnd mEnd)
    {blk0 blkEnd : ssa.SsaBlock} {inc0 incEnd : Slice ssa.ValId}
    (hblk0 : state.f.blocks.val[b0.val]? = some blk0)
    (hinc0 : lower_rt.Liveness.live_in live b0 = ok inc0)
    (hblkEnd : state.f.blocks.val[bEnd.val]? = some blkEnd)
    (hincEnd : lower_rt.Liveness.live_in live bEnd = ok incEnd)
    (hStart : PhysLive state.locs (inc0.val ++ blk0.params.val) env0 m0) :
    PhysLive state.locs (incEnd.val ++ blkEnd.params.val) envEnd mEnd := by
  induction tr generalizing blk0 inc0 with
  | nil b env m =>
    have hbEq : blkEnd = blk0 := Option.some.inj (hblkEnd.symm.trans hblk0)
    have hiEq : incEnd = inc0 := Result.ok_injective (hincEnd.symm.trans hinc0)
    subst hbEq; subst hiEq
    exact hStart
  | @cons b mid fin env0 env1 env2 m0 m1 m2 edge hExitState hStep rest ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMidLive⟩ := hStep
    exact ih edge.hdestBlk edge.hdestIncoming hblkEnd hincEnd hMidLive

/-- Constructive multi-step executor: given ANY finite list of valid CFG edges
`b₀ → b₁ → … → bₙ` and initial `PhysLive` at `b₀`, constructs the complete `CfgTrace`
and proves final `PhysLive` at `bₙ` (executing `physMach_cfg_step_sound` at every hop). -/
theorem physMach_cfg_path_sound
    {state : mach.Sel} {live : lower_rt.Liveness}
    {w : witness.FuncRegAllocWitness} {regs : mach.MoveRegs}
    (cfg : ValidatedPhysCfg state live w regs)
    {b0 bEnd : Usize} {env0 : SsaEnv UInt64} {m0 : PhysMach}
    (n : Nat)
    (buildStep : ∀ (step : Nat), step < n →
      ∀ (cur : Usize) (env : SsaEnv UInt64) (m : PhysMach)
        (curBlk : ssa.SsaBlock) (curInc : Slice ssa.ValId),
        state.f.blocks.val[cur.val]? = some curBlk →
        lower_rt.Liveness.live_in live cur = ok curInc →
        PhysLive state.locs (curInc.val ++ curBlk.params.val) env m →
        ∃ (nxt : Usize) (edge : CfgBlockEdgeData cfg cur nxt),
          (step + 1 = n → nxt = bEnd) ∧
          (∀ (hc : cur.val < cfg.calls.val.length),
            (physMachExecPrefix edge.srcBlk (cfg.calls.val[cur.val]).val edge.stepData env m
              edge.srcBlk.instrs.val.length le_rfl).2 = physMachOfMoveState edge.frame edge.base edge.mExit))
    (hZero : n = 0 → b0 = bEnd)
    {blk0 blkEnd : ssa.SsaBlock} {inc0 incEnd : Slice ssa.ValId}
    (hblk0 : state.f.blocks.val[b0.val]? = some blk0)
    (hinc0 : lower_rt.Liveness.live_in live b0 = ok inc0)
    (hblkEnd : state.f.blocks.val[bEnd.val]? = some blkEnd)
    (hincEnd : lower_rt.Liveness.live_in live bEnd = ok incEnd)
    (hStart : PhysLive state.locs (inc0.val ++ blk0.params.val) env0 m0) :
    ∃ envEnd mEnd,
      Nonempty (CfgTrace cfg b0 env0 m0 bEnd envEnd mEnd) ∧
      PhysLive state.locs (incEnd.val ++ blkEnd.params.val) envEnd mEnd := by
  induction n generalizing b0 env0 m0 blk0 inc0 with
  | zero =>
    have heq := hZero rfl
    subst heq
    have hbEq : blkEnd = blk0 := Option.some.inj (hblkEnd.symm.trans hblk0)
    have hiEq : incEnd = inc0 := Result.ok_injective (hincEnd.symm.trans hinc0)
    subst hbEq; subst hiEq
    exact ⟨env0, m0, ⟨CfgTrace.nil b0 env0 m0⟩, hStart⟩
  | succ k ih =>
    obtain ⟨nxt, edge, hLast, hExitState⟩ :=
      buildStep 0 (Nat.zero_lt_succ k) b0 env0 m0 blk0 inc0 hblk0 hinc0 hStart
    have hsrcEqBlk : edge.srcBlk = blk0 := Option.some.inj (edge.hsrcBlk.symm.trans hblk0)
    have hsrcEqInc : edge.srcIncoming = inc0 := Result.ok_injective (edge.hsrcIncoming.symm.trans hinc0)
    have hStart' : PhysLive state.locs (edge.srcIncoming.val ++ edge.srcBlk.params.val) env0 m0 := by
      rwa [hsrcEqBlk, hsrcEqInc]
    obtain ⟨env1, m1, hStep⟩ := physMach_cfg_step_sound cfg edge hStart' hExitState
    have hMidLive : PhysLive state.locs (edge.destIncoming.val ++ edge.destBlk.params.val) env1 m1 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hML⟩ := hStep
      exact hML
    obtain ⟨envEnd, mEnd, ⟨rest⟩, hFinalLive⟩ :=
      ih (b0 := nxt) (env0 := env1) (m0 := m1)
        (fun s hs cur env m curBlk curInc h1 h2 h3 =>
          let ⟨nxt', edge', hL, hE⟩ := buildStep (s + 1) (Nat.succ_lt_succ hs) cur env m curBlk curInc h1 h2 h3
          ⟨nxt', edge', fun hsk => hL (by omega), hE⟩)
        (fun hk0 => hLast (by omega))
        edge.hdestBlk edge.hdestIncoming hMidLive
    exact ⟨envEnd, mEnd, ⟨CfgTrace.cons edge hExitState hStep rest⟩, hFinalLive⟩

end BeamcProofs.Sim.SsaToMach.PhysMachRegCheckBridge
