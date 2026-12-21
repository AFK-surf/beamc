import BeamcProofs.Sim.F0.CertBridgeFunc
import BeamcProofs.CertCheck.SegprodAbsorbStep

/-!
# `E2-SEGSOUND-PREMISES` (1) and (2) from the accepted certificate (P3, 12-21)

P4's segment walk takes two facts about the function's labels as named premises:
`SegprodTrace.LabelsBelow mf` (every `Label l` has `l < num_labels`, used by `SegprodAbsorbStep`
/ `SegprodLabelPos`) and `F0.LabelsUnique mf.ops` (each label bound once). Both are the
certificate checker's `ProgOk.labels` check (`check_func_cert`, `cert.rs` why 54: a label
`≥ num_labels` or bound twice is refused), which `CertBridge.check_func_cert_ok` already exposes:
the table `label_at` has length `num_labels` and is the ops' label table (`LabelsOf`), and the
ops fit below `NONE - 3` (why 58).

* `labelsBelow_of_labelsOf`: a label table of length `n` that is the ops' (`LabelsOf`), with the
  ops below `NONE`, puts every `Label l` below `n`.
* `labelsUnique_of_labelsOf`: such a table binds each label once.
* `labelsBelow_of_cert` / `labelsUnique_of_cert`: both from `check_func_cert … = ok (Ok ())`.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.SegprodLabelsCert

open BeamcProofs.Sim.F0.CertCheck (LabelsOf labelPos NONE)
open BeamcProofs.CertCheck.SegprodTrace (LabelsBelow)
open BeamcCore.MachVerify

/-- **A label table that is the ops' bounds their labels** by its length (the ops below `NONE`,
so a bound label's position is not the table's `NONE` default). -/
theorem labelsBelow_of_labelsOf {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : List Nat}
    (h : LabelsOf mf.ops.val labels) (len : labels.length = mf.num_labels.val)
    (fit : mf.ops.val.length + 3 ≤ NONE) : LabelsBelow mf := by
  intro k l hk
  have e := h.complete l k hk
  have hkl : k < mf.ops.val.length := (List.getElem?_eq_some_iff.mp hk).1
  rw [← len]
  unfold labelPos at e
  rcases hl : labels[l.val]? with _ | q
  · rw [hl, Option.getD_none] at e
    rw [← e] at hkl
    unfold NONE at hkl fit
    omega
  · exact (List.getElem?_eq_some_iff.mp hl).1

/-- **A label table that is the ops' binds each label once.** -/
theorem labelsUnique_of_labelsOf {ops : List beamc_core.mach.MachOp} {labels : List Nat}
    (h : LabelsOf ops labels) : BeamcProofs.Sim.F0.LabelsUnique ops := by
  intro l k k' hk hk'
  have e1 := h.complete l k hk
  have e2 := h.complete l k' hk'
  omega

/-- **`E2-SEGSOUND-PREMISES` (1)**: an accepted certificate gives `LabelsBelow mf`. -/
theorem labelsBelow_of_cert {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : BeamcCore.Opt.Target}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {cert : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : mach_verify.cert.check_func_cert prog fi target mf cert = .ok (.Ok ())) :
    LabelsBelow mf := by
  obtain ⟨_lf, _x, -, -, -, -, -, -, -, hlab, -, hfit, hlen, -⟩ :=
    BeamcProofs.Sim.F0.CertBridge.check_func_cert_ok h
  exact labelsBelow_of_labelsOf hlab (by simpa using hlen) hfit

/-- **`E2-SEGSOUND-PREMISES` (2)**: an accepted certificate gives `F0.LabelsUnique mf.ops`. -/
theorem labelsUnique_of_cert {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : BeamcCore.Opt.Target}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {cert : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : mach_verify.cert.check_func_cert prog fi target mf cert = .ok (.Ok ())) :
    BeamcProofs.Sim.F0.LabelsUnique mf.ops.val := by
  obtain ⟨_lf, _x, -, -, -, -, -, -, -, hlab, -⟩ := BeamcProofs.Sim.F0.CertBridge.check_func_cert_ok h
  exact labelsUnique_of_labelsOf hlab

end BeamcProofs.CertCheck.SegprodLabelsCert
