import BeamcCore.Mach.Funs
import BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Sim.SsaToMach.MachLowerLocations

open Aeneas Aeneas.Std Result ControlFlow WP
open BeamcCore.Opt BeamcCore.Mach
open BeamcCore.Opt.RegProofs (allowed in_set_spec)
open BeamcProofs.Ssa (bind_eq_ok spec_iff_ok vidx_ok cast_usize)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc (MachLocOK)

/-- The production selector's register table scan agrees with the membership
test already verified for the oracle checker. -/
theorem register_allowed_spec (registers : Slice U8) (reg : U8) :
    mach.register_allowed registers reg ⦃ allowed =>
      allowed = true ↔ reg.val ∈ registers.val.map (·.val) ⦄ := by
  simpa only [mach.register_allowed, mach.register_allowed_loop, mach.register_allowed_loop.body,
    opt.regcheck.in_set, opt.regcheck.in_set_loop, opt.regcheck.in_set_loop.body] using
    in_set_spec registers reg

theorem reg_info_tables {target : Target} {registers : beamc_core.mach.RegInfo}
    (run : mach.reg_info target = ok registers) :
    registers.alloc.val.map (·.val) = allowed target false ∧
      registers.falloc.val.map (·.val) = allowed target true := by
  cases target <;> simp only [mach.reg_info] at run <;> cases Result.ok_injective run <;>
    simp [beamc_core.mach.X86_REGS, beamc_core.mach.A64_REGS, beamc_core.mach.X86_ALLOC,
      beamc_core.mach.X86_FALLOC, beamc_core.mach.A64_ALLOC, beamc_core.mach.A64_FALLOC,
      allowed, Array.make, Array.to_slice]

/-- The successful result exposes the accepted production assignment table,
the defined-value check and the actual per-block interference check. -/
theorem validate_regalloc_w_checks {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (run : mach.validate_regalloc_w f live webs t w = ok (.Ok locs)) :
    w.func = f.id ∧ w.frame_size.val % 8 = 0 ∧ w.frame_size ≤ mach.MAX_SPILL_BYTES ∧
      ∃ ri empty marks,
        mach.reg_info t = ok ri ∧
        alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
          witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new _)
          f.val_types.len none = ok empty ∧
        mach.validate_regalloc_w_loop0 f.val_types w.frame_size w.assignments
          ri.alloc ri.falloc f.val_types.len empty (-1)#i64 true false 0#usize =
          ok (locs, true, false) ∧
        mach.validate_regalloc_w_loop1 f.blocks locs true 0#usize = ok true ∧
        mach.validate_regalloc_w_loop2 f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types f.blocks f.val_types live webs t locs true
          0#usize { marks := marks, cur := 0#u32 } = ok true := by
  simp only [mach.validate_regalloc_w] at run
  obtain ⟨ri, selected, rest⟩ := (bind_eq_ok _ _ _).mp run
  have idCheck : core.cmp.PartialEq.ne.trait_default
      ssa.FuncId.Insts.CoreCmpPartialEqFuncId w.func f.id =
      ok (!(decide (w.func = f.id))) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq]
  rw [idCheck, bind_ok] at rest
  split at rest
  · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
    cases Result.ok_injective impossible
  · rename_i sameId
    obtain ⟨remainder, modulo, rest⟩ := (bind_eq_ok _ _ _).mp rest
    split at rest
    · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective impossible
    · rename_i aligned
      split at rest
      · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
        cases Result.ok_injective impossible
      · rename_i bounded
        obtain ⟨empty, allocated, rest⟩ := (bind_eq_ok _ _ _).mp rest
        obtain ⟨⟨out, accept, badFloat⟩, assignments, rest⟩ := (bind_eq_ok _ _ _).mp rest
        change (if badFloat then _ else _) = _ at rest
        by_cases floatError : badFloat = true
        · rw [ite_eq_left floatError] at rest
          obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
          cases Result.ok_injective impossible
        · have clearFloat : badFloat = false := Bool.eq_false_of_not_eq_true floatError
          rw [ite_eq_right floatError] at rest
          subst badFloat
          cases accept <;> simp only [eq_self, Bool.false_eq_true, ite_true, ite_false] at rest
          · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
            cases Result.ok_injective impossible
          · obtain ⟨defined, definitions, rest⟩ := (bind_eq_ok _ _ _).mp rest
            cases defined <;> simp only [eq_self, Bool.false_eq_true, ite_true, ite_false] at rest
            · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
              cases Result.ok_injective impossible
            · simp only [lift, bind_ok] at rest
              iterate 3
                obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
              obtain ⟨marks, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
              obtain ⟨blocks, checked, rest⟩ := (bind_eq_ok _ _ _).mp rest
              cases blocks <;> simp only [eq_self, Bool.false_eq_true, ite_true, ite_false] at rest
              · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
                cases Result.ok_injective impossible
              · cases Result.ok_injective rest
                have idEq : w.func = f.id := UScalar.eq_of_val_eq (by simpa using sameId)
                have remEq : remainder = 0#u32 := UScalar.eq_of_val_eq (by simpa using aligned)
                obtain ⟨actual, computed, equation⟩ := (spec_iff_ok _ _).mp
                  (U32.rem_spec w.frame_size (y := 8#u32) (by decide))
                have same := Result.ok_injective (computed.symm.trans modulo)
                have divisible : w.frame_size.val % 8 = 0 := by
                  rw [same, remEq] at equation
                  simpa using equation.symm
                exact ⟨idEq, divisible, le_of_not_gt bounded, ri, empty, marks,
                  selected, allocated, assignments, definitions, checked⟩

/-- Each assigned table entry is valid for the declared type and spill area. -/
def LocationsOK (target : Target) (frame : U32) (types : alloc.vec.Vec ssa.ValType)
    (locs : alloc.vec.Vec (Option witness.PhysLoc)) : Prop :=
  ∀ (index : Nat) loc, locs.val[index]? = some (some loc) →
    ∃ ty, types.val[index]? = some ty ∧ MachLocOK target ty frame loc

private theorem LocationsOK.set {target frame types locs index loc ty}
    (before : LocationsOK target frame types locs)
    (typed : types.val[index.val]? = some ty) (valid : MachLocOK target ty frame loc) :
    LocationsOK target frame types (locs.set index (some loc)) := by
  intro j written selected
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at selected
  by_cases same : index.val = j
  · subst j
    simp at selected
    obtain ⟨_, rfl⟩ := selected
    exact ⟨ty, typed, valid⟩
  · exact before j written (by simpa [same] using selected)

private theorem checked_register_membership {registers : Slice U8} {r : U8} {flag : Bool}
    (run : mach.register_allowed registers r = ok flag) :
    flag = true ↔ r.val ∈ registers.val.map (·.val) := by
  simpa only [run, WP.spec_ok] using register_allowed_spec registers r

private theorem assignment_locations {t : Target} {frame : U32}
    {types : alloc.vec.Vec ssa.ValType} {assignments : alloc.vec.Vec (ssa.ValId × witness.PhysLoc)}
    {regs : beamc_core.mach.RegInfo} {nv : Usize} {empty output : alloc.vec.Vec (Option witness.PhysLoc)}
    (tables : mach.reg_info t = ok regs) (initial : LocationsOK t frame types empty)
    (run : mach.validate_regalloc_w_loop0 types frame assignments regs.alloc regs.falloc nv
      empty (-1)#i64 true false 0#usize = ok (output, true, false)) :
    LocationsOK t frame types output := by
  obtain ⟨gprs, fprs⟩ := reg_info_tables tables
  unfold mach.validate_regalloc_w_loop0 at run
  refine loop_success _
    (fun (locs, _, accept, badFloat, _) =>
      accept = true → badFloat = false → LocationsOK t frame types locs)
    (fun (locs, accept, badFloat) =>
      accept = true → badFloat = false → LocationsOK t frame types locs)
    ?_ ?_ _ _ (fun _ _ => initial) run rfl rfl
  · rintro ⟨locs, previous, accept, badFloat, index⟩ next invariant step
    simp only [mach.validate_regalloc_w_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨⟨v, loc⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨written, _, nextAccept, nextBadFloat⟩, changeAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, finished⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective finished
      intro accepts safeFp
      split at changeAt
      · cases Result.ok_injective changeAt
        contradiction
      · split at changeAt
        · cases Result.ok_injective changeAt
          contradiction
        · obtain ⟨ty, readType, changeAt⟩ := (bind_eq_ok _ _ _).mp changeAt
          obtain ⟨⟨valid, wrongClass⟩, checked, changeAt⟩ := (bind_eq_ok _ _ _).mp changeAt
          obtain ⟨⟨old, back⟩, update, finalState⟩ := (bind_eq_ok _ _ _).mp changeAt
          cases Result.ok_injective finalState
          obtain ⟨_, atType⟩ := vidx_ok _ _ _ readType
          have typed : types.val[(UScalar.cast .Usize v).val]? = some ty := by
            rw [List.getElem?_eq_getElem (by assumption), ← atType]
          obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ old back update
          subst nextAccept
          subst nextBadFloat
          have accepted : accept = true ∧ badFloat = false ∧ MachLocOK t ty frame loc := by
            cases loc with
            | Reg reg =>
              simp only [mach.is_fpr, beamc_core.mach.FPR_BASE, bind_ok] at checked
              split at checked
              · rename_i isFloat
                obtain ⟨member, allowedReg, checked⟩ := (bind_eq_ok _ _ _).mp checked
                obtain ⟨mismatch, sameType, checked⟩ := (bind_eq_ok _ _ _).mp checked
                have fields := Prod.mk.inj (Result.ok_injective checked)
                have low : ¬ reg.val < 32 := by scalar_tac
                obtain ⟨priorSafe, classSafe⟩ := Bool.or_eq_false_iff.mp fields.2
                obtain ⟨regAllowed, typeMatches⟩ := Bool.or_eq_false_iff.mp classSafe
                have memberTrue : member = true := by simpa using regAllowed
                have typeEq : ty = .F64 := by
                  rw [typeMatches] at sameType
                  cases ty <;>
                    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]
                      at sameType ⊢
                exact ⟨fields.1, priorSafe, by
                  simp only [MachLocOK, ite_eq_right low]
                  exact ⟨typeEq, fprs ▸ (checked_register_membership allowedReg).mp memberTrue⟩⟩
              · rename_i isGeneral
                obtain ⟨member, allowedReg, checked⟩ := (bind_eq_ok _ _ _).mp checked
                have fields := Prod.mk.inj (Result.ok_injective checked)
                have low : reg.val < 32 := by scalar_tac
                have left := Bool.and_eq_true_iff.mp fields.1
                exact ⟨left.1, fields.2, by
                  simp only [MachLocOK, ite_eq_left low]
                  exact gprs ▸ (checked_register_membership allowedReg).mp left.2⟩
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
                    have offNonnegative : 0 ≤ off.val := by scalar_tac
                    have modSpec := I32.rem_spec off (y := 8#i32) (by decide)
                    rw [modRun, WP.spec_ok] at modSpec
                    have plus := IScalar.add_equiv (IScalar.cast .I64 off) 8#i64
                    rw [sum] at plus
                    simp at plus
                    have remainderZero : rem.val = 0 := by simpa using zeroRem
                    have alignedOffset : off.val % 8 = 0 := by
                      rw [← Int.tmod_eq_emod_of_nonneg offNonnegative]
                      simpa using modSpec.symm.trans remainderZero
                    have frameCast : (UScalar.hcast .I64 frame).val = frame.val := by
                      rw [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq]
                      have limit := frame.bv.isLt
                      change frame.val < 4294967296 at limit
                      apply Int.bmod_eq_of_le <;> norm_num
                      omega
                    have fitsFrame : last.val ≤ (UScalar.hcast .I64 frame).val :=
                      le_of_not_gt notTooFar
                    rw [frameCast, plus.2.2.1] at fitsFrame
                    exact ⟨accepted, fields.2, offNonnegative, alignedOffset, fitsFrame⟩
          exact (invariant accepted.1 accepted.2.1).set typed accepted.2.2
    · cases Result.ok_injective step
  · rintro ⟨locs, previous, accept, badFloat, index⟩ final invariant step
    simp only [mach.validate_regalloc_w_loop0.body, lift, bind_ok] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step
      exact invariant

/-- Each entry returned by the actual selector has a type and a physical location
valid for this target and the accepted spill frame. -/
theorem validate_regalloc_w_locations {f : ssa.SsaFunction} {live : lower_rt.Liveness}
    {webs : lower_rt.BsWebs} {t : Target} {w : witness.FuncRegAllocWitness}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (run : mach.validate_regalloc_w f live webs t w = ok (.Ok locs)) :
    LocationsOK t w.frame_size f.val_types locs := by
  obtain ⟨_, _, _, regs, empty, _, resolved, allocated, assignments, _, _⟩ :=
    validate_regalloc_w_checks run
  apply assignment_locations resolved _ assignments
  have spec := alloc.vec.Vec.resize_spec
    (core.option.Option.Insts.CoreCloneClone witness.PhysLoc.Insts.CoreCloneClone)
    (alloc.vec.Vec.new (Option witness.PhysLoc)) f.val_types.len none rfl
  rw [allocated, WP.spec_ok] at spec
  intro index loc entry
  rw [spec] at entry
  simp [List.resize, List.getElem?_replicate, alloc.vec.Vec.new] at entry

end BeamcProofs.Sim.SsaToMach.MachLowerLocations
