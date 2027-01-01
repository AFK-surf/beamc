import BeamcProofs.CertCheck.ArenaFactsOk
import BeamcProofs.CertCheck.CheckMachAll
import BeamcProofs.CertCheck.StartReadsOf
import BeamcProofs.RouteB.Checker.CutStepGlue
import BeamcProofs.RouteB.Checker.FinPre
import BeamcProofs.RouteB.Checker.WordRule
import BeamcProofs.Top.CutFnStat
import BeamcProofs.Top.F0.CutAccepted
import BeamcProofs.Top.F0.CutStats

/-!
# Real compiled CUT witness for `inv0` premises on `stF0` function 2 (`fnC`, `CUTWALK-INV0-REAL-WITNESS`)

On the really compiled F0 sample `stF0`, function `2` (`fnC`, `CutCerts.cert2`), already accepted
by the extracted checker `check_program_cut` in the kernel (`CutAccepted.accepted_f0`):

* `GcGrows` is discharged unconditionally by `RouteB.Checker.CutStepGlue.gcGrows` (no longer a
  hypothesis as in `CertCheck/Inv0Max.lean`);
* `check_mach_listed` finishes with `d.arE.overflow = false` (`CheckMachAll.checkMach_allPaths`
  with `CutStepGlue.gcGrows`);
* `Walk.Facts d.arE` (including `ValKids` on value nodes) and `d.arE.nodes.val.length ≤ 1048576`
  follow from `d.facts : arena_facts_ok d.arE = ok true` (`ArenaFactsOk.facts_of_ok`), giving
  `WordRule.ArenaWF d.arE`;
* `CutCerts.cert2`'s contract at cut `0` names a real value leaf
  `((MachLoc.Reg 7#u32), (LocMeaning.Val 0#u8 (ValExpr.Val 0#u32)))`, and `check_mach`'s accepted
  start run puts `.Val 0#u32` into the arena, so `d.arE` is **non-empty** (`0 < d.arE.nodes.val.length`);
* `StartReads` names no `NONE` value (`CutFnStat.named_ne_none`).

This module is a pure leaf outside `Top.Headline`'s import closure (zero `closure_sha256` change).
It witnesses the `inv0` premises on `stF0`'s real compiled `fnC` cut; a `hello88` module cut with
a full `Boot` state remains separate if required by `PER_PROCESS_GAPS.jsonl`.
-/

namespace BeamcProofs.Top.F0.Inv0Witness

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArenaFactsOk (facts_of_ok)
open BeamcProofs.CertCheck.CheckMachAll (checkMach_allPaths)
open BeamcProofs.CertCheck.CutWalk (GcGrows StartRun)
open BeamcProofs.CertCheck.StartCoh (Named)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.CutStepGlue (gcGrows)
open BeamcProofs.RouteB.Cut.Word (ArenaWF)
open BeamcProofs.Sim.F0.WitnessStF0 (fnC)
open BeamcProofs.Top.CutCtxOf (CutFnData)
open BeamcProofs.Top.CutProg (exists_data)
open BeamcProofs.Top.F0.CutAccepted (accepted_f0)
open BeamcProofs.Top.F0.CutCerts (cert2 certsF0)
open BeamcProofs.Top.F0.CutStats (envF0 linked_f0 noMakeFun_f0 rt_f0 rt_of_all)
open BeamcProofs.Top.F0.RunData (stF0)
open BeamcProofs.Top.General (lowOf)

/-- Every `CallRt` in `stF0` is in the certified set. -/
private theorem rt_f0_all : ∀ g pc s sp,
    (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive).prog.opAt g pc = some (.CallRt s sp) →
    s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
      s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun := by
  intro g pc s sp hop
  rcases rt_of_all rt_f0 g pc s sp hop with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- `stF0` function 2 (`fnC`) has `cert2`, whose cut 0 contract binds `Reg 7` to `Val 0`. -/
theorem cert2_has_val (hc : 0 < cert2.contracts.val.length) :
    (BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32,
      BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32)) ∈
      (cert2.contracts.val[0]).mach_locs.val := by
  change _ ∈ [(_, _), (_, _), (_, _), (_, _)]
  simp

/-- Any accepted `Arena` from `check_mach` with `arena_facts_ok = ok true` and `overflow = false`
satisfies both `Walk.Facts` (including `ValKids`) and `WordRule.ArenaWF`. -/
theorem facts_and_arenaWF {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hf : certcheck_mach.arena_facts_ok ar = ok true) (ho : ar.overflow = false) :
    Facts ar ∧ ArenaWF ar ∧ ar.nodes.val.length ≤ 1048576 := by
  obtain ⟨fa, hlen⟩ := facts_of_ok hf ho
  exact ⟨fa, (BeamcProofs.RouteB.Cut.Word.finPre_of_facts fa ar (List.prefix_refl _)).2, hlen⟩

/-- **Real compiled `inv0` premises for `stF0` function 2 (`fnC`, `cert2`)**:
`GcGrows` is discharged by `CutStepGlue.gcGrows`, `Facts` (with `ValKids`) and `ArenaWF` come from
`arena_facts_ok` and `checkMach_allPaths`, no contract value is `NONE`, and cut 0's contract names
a real value leaf `Val 0#u32` at `Reg 7`. -/
theorem fnC_inv0_premises :
    ∃ (sigs : Slice (U32 × U32)) (d : CutFnData),
      d.Accepts stF0.low .LinuxX86_64 stF0.mach certsF0 sigs 2 ∧
      d.lf.ssa = fnC ∧
      d.cert = cert2 ∧
      GcGrows ∧
      d.arE.overflow = false ∧
      Facts d.arE ∧
      ArenaWF d.arE ∧
      d.arE.nodes.val.length ≤ 1048576 ∧
      (∀ c (hc : c < d.cert.contracts.val.length) v,
        Named (d.cert.contracts.val[c]).mach_locs.val v →
          v ≠ ssa_sym.sym.NONE.val) ∧
      (∀ hc : 0 < d.cert.contracts.val.length,
        (BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32,
          BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32)) ∈
          (d.cert.contracts.val[0]).mach_locs.val) := by
  obtain ⟨sigs, D, W, -, A⟩ :=
    exists_data accepted_f0 (linked_f0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive)
      (lowOf stF0) none
      (by rw [BeamcProofs.Top.F0.ComposeWitness.funcs_len3]; decide)
      rt_f0_all
  have hg : 2 < stF0.mach.functions.val.length := by
    rw [BeamcProofs.Top.F0.ComposeWitness.funcs_len3]; decide
  have acc := A.acc 2 hg
  have hcert : (D 2).cert = cert2 := by
    have h := acc.cert
    simp [certsF0, BeamcProofs.Top.F0.RunData.slice] at h
    exact h.symm
  have hlf : (D 2).lf.ssa = fnC := by
    have h := BeamcProofs.Top.CutProg.row_of A BeamcProofs.Top.CutInst.hp_lowOf hg
    rcases BeamcProofs.Top.F0.CutSrcChecked.fn_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · omega
    · omega
    · exact e
  obtain ⟨ho, -, -⟩ := checkMach_allPaths gcGrows acc.listed acc.bifs
  obtain ⟨fa, wf, hlen⟩ := facts_and_arenaWF acc.facts ho
  refine ⟨sigs, D 2, acc, hlf, hcert, gcGrows, ho, fa, wf, hlen,
    BeamcProofs.Top.CutFnStat.named_ne_none acc
      (envF0 (World := Bool) BeamcProofs.Top.ThunkReturnLive.runtimeLive) (lowOf stF0) none,
    fun hc => by
      simp only [hcert] at hc ⊢
      exact cert2_has_val hc⟩

end BeamcProofs.Top.F0.Inv0Witness
