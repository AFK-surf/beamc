import BeamcProofs.RouteB.Checker.MachStepEffect

/-!
# The exception check after a call, non-exception path (E2 T11, L1 12-14)

After a call the producer folds `CmpRI cret, NONVALUE; Jcc Eq, raise` into the preceding barrier's
`exit = NONE`. On the non-exception path the `Jcc` is not taken: the return register is not the
compared word, every register and the memory are as before, and the machine is past the pair.
(The taken path is `PProp`, LV.)
-/

namespace BeamcProofs.RouteB.Checker.ExcCheck

open Aeneas.Std
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.MachStepEffect

/-- **T11, the non-exception path**: `CmpRI r, k` and a not-taken `Jcc Eq`. -/
theorem excCheck_not {ops : List beamc_core.mach.MachOp} {m0 m1 m2 : MState} {r : U8} {k : I32}
    {l : U32}
    (h0 : ops[m0.pc]? = some (.CmpRI r k)) (st0 : MachStep ops m0 m1)
    (h1 : ops[m1.pc]? = some (.Jcc .Eq l)) (st1 : MachStep ops m1 m2)
    (notExc : m1.condition .Eq = some false) :
    m0.regs r.val ≠ k.bv.signExtend 64 ∧ m2.regs = m0.regs ∧ m2.mem = m0.mem ∧ m2.env = m0.env ∧
      m2.pc = m0.pc + 2 := by
  obtain rfl := cmpRI_post h0 st0
  rcases jcc_post h1 st1 with ⟨taken, -⟩ | ⟨-, rfl⟩
  · rw [notExc] at taken; cases taken
  · simp only [MState.condition, MState.adv, MState.setFlags, cmpCond, Option.some.injEq,
      decide_eq_false_iff_not] at notExc
    exact ⟨notExc, rfl, rfl, rfl, rfl⟩

end BeamcProofs.RouteB.Checker.ExcCheck
