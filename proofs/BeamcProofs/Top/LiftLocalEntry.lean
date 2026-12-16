import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftCalleeEntry
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftLocalCallee

/-! # `LOCAL-ENTRY-F0`: the entry of a function a local call names

A placed local call (`call_last` / `call_only`) names a label `lab` of its module. The lifter
resolves it through the module's label table to a boxed function of the module, registered from the
`func_info` right before the label (`local_callee_shape`). The source
resolves the same label (`Frontend.target`) to the instruction after a `func_info` of the call's
arity (`LocalCallDecoded`); labels are unique (`LabelsUniqueF0`), so both name the same `func_info`,
the source enters the PC of that label and the callee's arity is the call's; its entry is a callee
entry (`calleeEntry_of_function`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift)

open private local_callee_row from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

set_option maxHeartbeats 3000000 in
/-- **`LOCAL-ENTRY-F0`.** -/
theorem localCalleeEntryF0 (facts : EntryLiftF0) (unique : UniqueIds) (labels : LabelsUniqueF0) :
    LiftF0Sites.LocalCalleeEntryF0 := by
  intro World runtime core _ real lifted folded s t site lab callee n spc setting allowed codeFits resolved decoded byte
  obtain ⟨labelAt, named⟩ := local_callee_row resolved
  -- the placed module, its plan row and its context
  obtain ⟨plan, info0, prep, _, atM, atMc, -⟩ := site.lifted.origin _ setting.prog
  have planEq : plan = real.plan := by
    have h : BeamcCore.Lift.ssa.program.lift_prepare real.beam = ok (.Ok plan) := prep
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  change real.beam.modules.val[info0.module.val]? = some site.lifted.input.m at atM
  obtain ⟨allF0, ctxModule, offsetsEq, ctxAtom, -⟩ := placement_module_source setting allowed site
  obtain ⟨i', atM', ctxRun⟩ := site.contextOrigin _ setting.prog
  change real.beam.modules.val[i']? = some site.lifted.input.m at atM'
  change Frontend.moduleContext real.link site.lifted.input.m
    (moduleLiterals real.link real.beam.modules.val i') = some site.context at ctxRun
  -- the function the label enters
  obtain ⟨info, g, tpc, bytes, d, ins, ins1, w, i1, fj, modK, gAt, gid, calleeAt, gMod, boxed, params,
    decodedRun, mEq, insAt, op, arg2, arityEq, nextAt, opL, i1v, lab1⟩ :=
    local_callee_shape real.lifts real.prepares real.decoded atM atMc info0.module.hBounds labelAt named
  have fnMod : site.fn.mod_atom.val = site.lifted.input.mc.mod_atom.val := site.functionMod.symm.trans ctxAtom
  have valid := Frontend.decode_module_validated decodedRun
  have uniq : ∀ (i j : Usize) (l : U32), beamc_core.beam.validate.label_of d i = ok (some l) →
      beamc_core.beam.validate.label_of d j = ok (some l) → i = j := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact labels d dv hl
  -- the source resolves `lab` to the instruction after the same `func_info`
  obtain ⟨zero, index, finfo, fx, fy, declared, targetAt, i0, finfoAt, fargs, fop, fdecl, spcAt⟩ := decoded
  rw [ctxModule, mEq] at targetAt finfoAt
  obtain ⟨insT, atT, labT⟩ := Frontend.target_is_label targetAt
  obtain ⟨iT, lT, iTv, lTv, labTk⟩ := label_of_labelAt atT labT lab.hBounds
  have labTd : beamc_core.beam.validate.label_of d iT = ok (some lT) := by
    rw [← labTk]; unfold beamc_core.beam.validate.label_of; rfl
  obtain rfl : lT = lab := UScalar.eq_of_val_eq lTv
  have same : iT = i1 := uniq _ _ _ labTd lab1
  subst same
  have indexEq : index = info.info_idx.val + 1 := by omega
  subst indexEq
  -- the `func_info` before it states the call's arity
  have finfoEq : finfo = ins := by
    simp only [Nat.add_sub_cancel] at finfoAt
    exact Option.some.inj (finfoAt.symm.trans insAt)
  subst finfoEq
  rw [fargs] at arg2
  obtain rfl : declared = w := by
    have := Option.some.inj arg2
    injection this
  have arity : info.arity.val = n.val := by
    rw [arityEq, UScalar.cast_val_eq, ← fdecl]
    exact Nat.mod_eq_of_lt (by have : (2:ℕ) ^ UScalarTy.U32.numBits = 4294967296 := rfl; omega)
  -- the entry
  have modK' : info.module = info0.module := UScalar.eq_of_val_eq modK
  have literalsEq := moduleLiterals_congr (link := real.link) atM' atM
  rw [literalsEq] at ctxRun
  refine ⟨g, tpc, calleeAt, gMod.trans fnMod.symm, boxed, by rw [params, arity], fun values width => ?_⟩
  have entered := calleeEntry_of_function facts unique setting allowed codeFits
    (by rw [gid]; exact calleeAt) (by rw [gid]; exact fj)
    (by rw [modK']; exact atM) (by rw [modK']; exact ctxRun) (ctxAtom.trans gMod.symm) spcAt
    (by have := (List.getElem?_eq_some_iff.mp nextAt).1; rw [mEq]; exact this)
    ⟨ins1, by rw [mEq]; exact nextAt, opL⟩ arity values width
  rw [gMod, ← fnMod] at entered
  exact entered

end BeamcProofs.Top.LiftHopGeneric
