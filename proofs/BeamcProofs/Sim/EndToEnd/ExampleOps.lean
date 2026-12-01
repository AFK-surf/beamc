/- A concrete legal physical register selection for a constant return. -/
import BeamcProofs.Sim.EndToEnd.LocalOps
import BeamcProofs.Sim.MachToIsa.Effects

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std beamc_core
open Spec.Mach (Star)

def exampleOps : Slice mach.MachOp := Slice.from [.MovRI 0#u8 42#u64] (by scalar_tac)

theorem example_ops_get {i : Nat} {op} (h : exampleOps.val[i]? = some op) :
    op = .MovRI 0#u8 42#u64 := by
  change ([mach.MachOp.MovRI 0#u8 42#u64] : List mach.MachOp)[i]? = some op at h
  cases i <;> simp_all

theorem example_labels : LocalLabels exampleOps.val 0 := by
  have hn : ∀ i l, ¬ LabelAt exampleOps.val l i := by
    intro i l h
    cases example_ops_get h
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  have h' := example_ops_get h
  cases cc <;> cases h'

def exampleMachine : MState := { pc := 0, regs := fun _ => 0, flags := none }

theorem example_op_run :
    Star (machLTS exampleOps.val) exampleMachine [] (exampleMachine.set 0 42).adv :=
  select_constant (d := 0#u8) (imm := 42#u64) rfl (by unfold IsGpr; decide)

end BeamcProofs.Sim.EndToEnd
