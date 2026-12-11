import BeamcProofs.Top.F0.RunData
import BeamcProofs.Sim.MachToIsa.MachEvLocal

/-!
# The local-op premises of `MachEvLocal` on the F0 sample

The local-op lemmas of `Sim/MachToIsa/MachEvLocal.lean` (`local_*_machEv`) take, per op, that its
registers are general-purpose (`IsGpr`) and that a jump's label is placed in the function
(`LabelAt`). This file discharges both on the machine code of the F0 sample, `RunData.stF0.mach`
(x86-64), for every op of every function:

* `f0_local_checks`: the Boolean check over the whole program, by evaluation (`rfl`).
* `f0_regs`: the `IsGpr` premises of `MovRI` / `MovRR` / `AluRI` / `CmpRI` / `Store` / `Load`.
* `f0_label`: every `Jmp` / `Jcc` label of a function is a `Label` of that function.
-/

namespace BeamcProofs.Top.F0.MachLocalOps

open Aeneas Aeneas.Std beamc_core BeamcProofs.Sim RunData

/-- The registers of a local op are general-purpose. -/
def localRegsOk : mach.MachOp → Bool
  | .MovRI d _ | .AluRI _ d _ | .CmpRI d _ => decide (d.val < 32)
  | .MovRR d r | .Store d r _ | .Load d r _ => decide (d.val < 32) && decide (r.val < 32)
  | _ => true

/-- The op is the label `l`. -/
def isLabel (l : Std.U32) : mach.MachOp → Bool
  | .Label l' => decide (l' = l)
  | _ => false

/-- Every jump of the op list names a label of the list. -/
def targetsPlaced (ops : List mach.MachOp) : Bool :=
  ops.all fun op => match op with
    | .Jmp l | .Jcc _ l => ops.any (isLabel l)
    | _ => true

/-- The check over every function of the F0 sample's machine code. -/
theorem f0_local_checks :
    stF0.mach.functions.val.all (fun f => f.ops.val.all localRegsOk && targetsPlaced f.ops.val) = true :=
  rfl

private theorem f0_function {f : BeamcCore.Mach.mach.PhysMachFunction} (member : f ∈ stF0.mach.functions.val) :
    f.ops.val.all localRegsOk = true ∧ targetsPlaced f.ops.val = true := by
  have each := List.all_eq_true.mp f0_local_checks f member
  simpa only [Bool.and_eq_true] using each

private theorem f0_op {f : BeamcCore.Mach.mach.PhysMachFunction} (member : f ∈ stF0.mach.functions.val)
    {op : mach.MachOp} (inside : op ∈ f.ops.val) : localRegsOk op = true :=
  List.all_eq_true.mp (f0_function member).1 op inside

/-- The `IsGpr` premises of the local-op lemmas, on every op of the F0 sample. -/
theorem f0_regs {f : BeamcCore.Mach.mach.PhysMachFunction} (member : f ∈ stF0.mach.functions.val)
    {op : mach.MachOp} (inside : op ∈ f.ops.val) :
    (∀ d imm, op = .MovRI d imm → IsGpr d) ∧
    (∀ d r, op = .MovRR d r → IsGpr d ∧ IsGpr r) ∧
    (∀ alu d imm, op = .AluRI alu d imm → IsGpr d) ∧
    (∀ a imm, op = .CmpRI a imm → IsGpr a) ∧
    (∀ r b off, op = .Store r b off → IsGpr r ∧ IsGpr b) ∧
    (∀ d b off, op = .Load d b off → IsGpr d ∧ IsGpr b) := by
  have ok := f0_op member inside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> subst op <;>
    simp_all [localRegsOk, IsGpr]

/-- Every label a jump of an F0 function names is placed in that function (`LabelAt`). -/
theorem f0_label {f : BeamcCore.Mach.mach.PhysMachFunction} (member : f ∈ stF0.mach.functions.val)
    {op : mach.MachOp} (inside : op ∈ f.ops.val) {l : Std.U32}
    (jump : (op = .Jmp l) ∨ ∃ c, op = .Jcc c l) : ∃ k, LabelAt f.ops.val l k := by
  have placed := List.all_eq_true.mp (f0_function member).2 op inside
  have found : f.ops.val.any (isLabel l) = true := by
    rcases jump with rfl | ⟨c, rfl⟩ <;> exact placed
  obtain ⟨labelOp, labelIn, labelIs⟩ := List.any_eq_true.mp found
  obtain ⟨k, below, atK⟩ := List.getElem_of_mem labelIn
  refine ⟨k, ?_⟩
  unfold LabelAt
  rw [List.getElem?_eq_getElem below, atK]
  cases labelOp <;> simp_all [isLabel]

end BeamcProofs.Top.F0.MachLocalOps
