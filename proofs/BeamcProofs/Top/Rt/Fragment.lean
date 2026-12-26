import BeamcProofs.Sim.F0.FragmentWitness
import BeamcProofs.Top.Rt.Shape

/-!
# The lift hop's witness: `rt.beam` is in the modelled fragment

Of the opcode groups of `InFragment` the module uses one instruction, `timeout` (22), which the front end lowers. Its
`try` names a label with a `try_case` after it (`HandlerHeads`).
-/

namespace BeamcProofs.Top.Rt.Fragment

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr BeamModule)
open BeamcProofs.Top.Fragment
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.F0.FragmentWitness (groupOps)
open BeamcProofs.Top.Rt.Data (beamModule)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem only_timeout : (beamModule.code.val.all fun ins =>
    !(groupOps.contains ins.opcode.val) || (ins.opcode.val == 22 && ins.args.val.isEmpty)) = true := by
  decide +kernel

theorem group_lowers (link : Frontend.Linkage) (literals : List (Option FullVal)) {ops : List Nat}
    (sub : ∀ o ∈ ops, o ∈ groupOps) : GroupLowers link beamModule literals ops := by
  intro ctx _ index ins found inGroup pc _
  have row := List.all_eq_true.mp only_timeout ins (List.mem_of_getElem? found)
  have grouped : groupOps.contains ins.opcode.val = true := by simpa using sub _ inGroup
  rw [grouped] at row
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at row
  obtain ⟨op, args⟩ := row
  have lowered : Frontend.lowerInstruction ctx pc ins = some [.exec .recvTimeout [] []] := by
    unfold Frontend.lowerInstruction
    rw [op, args]
    rfl
  unfold LiftGuard.lowerSource
  rw [lowered]
  rfl

/-- The label a handler instruction names. -/
def names (ins : BeamInstr) : Option Nat :=
  match (ins.args.val : List BeamArg)[1]? with
  | some (BeamArg.Label l) => some l.val
  | _ => none

/-- The label a `label` instruction defines. -/
def defines (ins : BeamInstr) : Option Nat :=
  match (ins.args.val : List BeamArg)[0]? with
  | some (BeamArg.Unsigned n) => some n.val
  | _ => none

/-- The opcode after a landing label. -/
def landsOn (target : Option Nat) (next : Nat) : Bool :=
  (List.range 45).all fun j => match beamModule.code.val[j]? with
    | some lab => lab.opcode.val != 1 || defines lab != target ||
        (beamModule.code.val[j + 1]?.map (·.opcode.val)) == some next
    | none => true

theorem heads : (beamModule.code.val.all fun ins =>
    ins.opcode.val != 62 && (ins.opcode.val != 104 || landsOn (names ins) 106)) = true := by decide +kernel

theorem handlerHeads : HandlerHeads beamModule := by
  intro i j ins lab l n insAt op target labAt isLabel label same
  have row := List.all_eq_true.mp heads ins (List.mem_of_getElem? insAt)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at row
  obtain ⟨notCatch, landing⟩ := row
  have isTry : ins.opcode.val = 104 := op.resolve_right notCatch
  have lands := landing.resolve_left (fun no => no isTry)
  have length : beamModule.code.val.length = 45 := by rfl
  have inside : j < 45 := by
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp labAt).1
  have there := List.all_eq_true.mp lands j (List.mem_range.mpr inside)
  have named : names ins = some l.val := by simp only [names, target]
  have defined : defines lab = some n.val := by simp only [defines, label]
  rw [labAt] at there
  simp only [isLabel, named, defined, same, bne_self_eq_false, Bool.false_or, beq_iff_eq, Option.map_eq_some_iff]
    at there
  obtain ⟨next, nextAt, nextOp⟩ := there
  exact ⟨next, nextAt, by rw [ite_eq_left isTry, nextOp]⟩

/-- **The decoded `rt.beam` is in the fragment**, under every linkage and literal list. -/
theorem inFragment (link : Frontend.Linkage) (literals : List (Option FullVal)) :
    InFragment link beamModule literals := by
  have g : ∀ ops, (∀ o ∈ ops, o ∈ groupOps) → GroupLowers link beamModule literals ops :=
    fun _ sub => group_lowers link literals sub
  exact {
    frame := g _ (by decide)
    typeTests := g _ (by decide)
    floats := g _ (by decide)
    tupleRecord := g _ (by decide)
    bits := g _ (by decide)
    timeout := g _ (by decide)
    metadata := g _ (by decide)
    testHeap := g _ (by decide)
    startMatch := g _ (by decide)
    bitFlags := g _ (by decide)
    createBin := g _ (by decide)
    bsMatch := g _ (by decide)
    putRecord := g _ (by decide)
    fieldLists := g _ (by decide)
    atomsUnique := by decide +kernel
    exportsUnique := by decide +kernel
    funIndexUnique := by decide +kernel
    funLabelUnique := by decide +kernel
    recordsUnique := by
      have none_ : beamModule.records.val = [] := by rfl
      rw [none_]
      exact ⟨List.nodup_nil, fun r member => absurd member (List.not_mem_nil)⟩
    handlerHeads := handlerHeads }

end BeamcProofs.Top.Rt.Fragment
