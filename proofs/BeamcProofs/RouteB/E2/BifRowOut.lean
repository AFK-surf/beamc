import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.FullReprFacts

/-!
# `BifRowOut`: the BIF outcome of a barrier row (P3 / P1, `TAILMFA-U1`, 12-16)

The one shape both BIF-running rows give at a paired barrier (BAR-ROW `bifRowOut_bifDirect`,
BAR-ROW-MFA `barrier_rowSat_applyMfaPacked`, `RouteB/E2/BarRow.lean`, #1835) and that P1's
row-parameterised U1 (`RouteB/Checker/U1RaisedRow.lean`) consumes. Its own file so both lines can
name it without importing each other.
-/

namespace BeamcProofs.RouteB.E2

open Aeneas Aeneas.Std beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **The BIF outcome of a barrier row**, shared by the direct-BIF and packed-MFA rows (P1 12-16
22:22): the argument words represent the arguments, `bifStep` gives the outcome, a return leaves its
value in `resWord` and `retReg ≠ sent`, a raise sets `retReg = sent` with the exception in `ctx`.
For `.bifDirect`: args `arg 2..`, result `retReg`, `sent = theNonValue`; for `.applyMfaPacked`:
args `ctx` `x0..`, result `ctx` `x0`, `sent = 0`. -/
structure BifRowOut (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (s : State W) (tr : Trace) (w₁ : W) (s' : State W) (m f : Nat)
    (argWords : List (BitVec 64)) (resWord sent : BitVec 64) : Prop where
  out : ∃ vals outcome, ArgsRepr (heapView arch prog s) argWords vals ∧
    runtime.bifStep s.proc.world (prog.modAtom s.func) m f vals = (outcome, w₁, tr) ∧
    (∀ v, outcome = .returned v →
      FullRepr (heapView arch prog s') resWord v ∧ s'.m.regs arch.retReg ≠ sent) ∧
    (∀ e, outcome = .raised e → s'.m.regs arch.retReg = sent ∧ ExcOf arch abi prog s' e)

end BeamcProofs.RouteB.E2
