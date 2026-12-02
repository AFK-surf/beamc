import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceValues

namespace BeamcProofs.Opt.FullPassSound.Fold

open Spec FullMachine FullSsa
open Gvn (ReferenceRun ReferenceTransfer)

/-- A register read in one reference activation comes either from the
actual entry arguments or from a concrete write in that activation. -/
theorem reference_register_origin {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (history : ReferenceRun cfg runtime program process args callers state) {slot : Nat}
    {value : FullVal} (read : state.frame.regs slot = some value) :
    args[slot]? = some value ∨
      ∃ earlier later writes,
        ReferenceRun cfg runtime program process args callers earlier ∧
        ReferenceTransfer runtime program earlier later writes ∧
        cfg.edge earlier.frame.point.pc later.frame.point.pc writes ∧
        slot ∈ writes ∧ later.frame.regs slot = some value := by
  induction history with
  | entry => exact .inl read
  | @take earlier later writes previous transfer edge ih =>
    by_cases written : slot ∈ writes
    · exact .inr ⟨earlier, later, writes, previous, transfer, edge, written, read⟩
    · exact ih ((transfer.registers.registers.unchanged slot written).symm.trans read)

end BeamcProofs.Opt.FullPassSound.Fold
