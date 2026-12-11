/-
R10 witness of `InFragment` (`Top.Fragment.InFragment`, the top theorems' premise `inFragment`) on
the F0 sample: the decoded module of the run (`F0.RunData.stF0.modules`, `F0-RUN-TRACE`: P3's export
of `beam::decode_module` + `take_reflection_chunks` on `tests/fixtures/f0/f0.beam`, checked by
`f0-rundata.sh --check`) lies in the modelled fragment for every `link` and literal list.

The fragment facts are decided on that data (`decide`): none of its instructions belongs to a
`SCOPE-FRAGMENT` group (so every `GroupLowers` field holds), and its atom, export, lambda and
record tables are duplicate-free.
-/
import BeamcProofs.Top.Fragment
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Top.FragmentDecide

namespace BeamcProofs.Sim.F0.FragmentWitness

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.Fragment
open BeamcProofs.Spec FullMachine

/-- Every opcode of the `SCOPE-FRAGMENT` groups. -/
def groupOps : List Nat :=
  frameOps ++ typeTestOps ++ floatOps ++ tupleRecordOps ++ bitOps ++ timeoutOps ++ metadataOps ++
    testHeapOps ++ startMatchOps ++ bitFlagsOps ++ createBinOps ++ bsMatchOps ++ putRecordOps ++
    fieldListOps

/-- A decidable sufficient condition for `InFragment`: no instruction of a group, and the
uniqueness facts. -/
def fragmentCheck (m : beam.BeamModule) : Bool :=
  m.code.val.all (fun ins => !(groupOps.contains ins.opcode.val)) &&
    decide m.atoms.val.Nodup &&
    decide (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup &&
    decide (m.funs.val.map fun f => f.index.val).Nodup &&
    decide (m.funs.val.map fun f => f.label.val).Nodup &&
    decide (m.records.val.map fun r => r.name_atom.val).Nodup &&
    m.records.val.all (fun r => decide (r.field_atoms.val.map (·.val)).Nodup) &&
    m.code.val.all (fun ins => ins.opcode.val != 104 && ins.opcode.val != 62)

private theorem groupLowers_of_absent {link : Frontend.Linkage} {m : beam.BeamModule}
    {literals : List (Option FullVal)} {ops : List Nat}
    (sub : ∀ o ∈ ops, o ∈ groupOps)
    (absent : m.code.val.all (fun ins => !(groupOps.contains ins.opcode.val)) = true) :
    GroupLowers link m literals ops := by
  intro ctx _ index ins hins hop
  exfalso
  have mem := List.mem_of_getElem? hins
  have hf := List.all_eq_true.mp absent ins mem
  have ht : groupOps.contains ins.opcode.val = true := by simpa using sub _ hop
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- `fragmentCheck` is sound for `InFragment`. -/
theorem inFragment_of_check {m : beam.BeamModule} (h : fragmentCheck m = true)
    (link : Frontend.Linkage) (literals : List (Option FullVal)) :
    InFragment link m literals := by
  simp only [fragmentCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨absent, atoms⟩, exps⟩, idx⟩, labels⟩, recs⟩, fields⟩, noHandlers⟩ := h
  have g : ∀ ops, (∀ o ∈ ops, o ∈ groupOps) → GroupLowers link m literals ops :=
    fun ops sub => groupLowers_of_absent sub absent
  refine ⟨g _ ?_, g _ ?_, g _ ?_, g _ ?_, g _ ?_, g _ ?_, g _ ?_, g _ ?_, g _ ?_, g _ ?_,
    g _ ?_, g _ ?_, g _ ?_, g _ ?_, atoms, exps, idx, labels, ⟨recs, ?_⟩, ?_⟩
  rotate_right
  · intro i _ ins _ _ _ hins hop
    have hf := List.all_eq_true.mp noHandlers ins (List.mem_of_getElem? hins)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    omega
  all_goals first
    | (intro o ho; simp only [groupOps, List.mem_append]; simp_all)
    | (intro r hr; simpa using List.all_eq_true.mp fields r hr)

/-- The decoded module of the F0 run. -/
def f0Module : beam.BeamModule := BeamcProofs.Top.F0.RunData.stF0.modules[0]'(by decide)

theorem f0Module_check : fragmentCheck f0Module = true := by decide

/-- **R10 witness of `InFragment`**: the decoded module of the F0 run lies in the modelled
fragment for every atom namespace and literal list. -/
theorem f0_inFragment (link : Frontend.Linkage) (literals : List (Option FullVal)) :
    InFragment link f0Module literals :=
  inFragment_of_check f0Module_check link literals

/-- **R10 witness of the premise `InFragmentAll`** (`Top.InFragmentRest`, the fields the
certified build does not decide): on the F0 module, projected from `f0_inFragment`. -/
theorem f0_inFragmentRest (link : Frontend.Linkage) (literals : List (Option FullVal)) :
    BeamcProofs.Top.InFragmentRest link f0Module literals :=
  have h := f0_inFragment link literals
  { floats := h.floats, tupleRecord := h.tupleRecord, bits := h.bits, metadata := h.metadata,
    startMatch := h.startMatch, bitFlags := h.bitFlags, createBin := h.createBin,
    bsMatch := h.bsMatch, putRecord := h.putRecord, fieldLists := h.fieldLists,
    atomsUnique := h.atomsUnique }

end BeamcProofs.Sim.F0.FragmentWitness
