/-
# The Bridge on the main chain

`CompileSpec.strictChecked` (`Top/Pipeline.lean`) states that a certified build's
`check_program_strict` accepted the selected program. The `orch` slice's constant is the
`mach_verify` slice's extracted definition, so the Bridge reads that field directly: every function
of the selected program has an `Fx` that `Fits` the Lean program and passes the mirror's
`checkFunc`.
-/
import BeamcProofs.Sim.F0.CertBridgeFunc
import BeamcProofs.Top.Pipeline

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcProofs.Top (CompileSpec certified)

/-- **The Bridge from `CompileSpec`**: a certified build (`certified mode = true`) whose selected
functions sit in the Lean program `P` (`MfIn`, PhysReg roots read through the target's CSR list) gives, for every function `g`, an `Fx` of function
`g` that `Fits` `P` and passes `checkFunc`. -/
theorem compileSpec_fits {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : BeamcProofs.Top.Stages}
    (spec : CompileSpec mode raw target witness extra st) (hc : certified mode = true)
    (linear : BeamcProofs.Top.cutSwitch mode = false)
    {P : Prog} (hin : ∀ g (hg : g < st.mach.functions.val.length),
      MfIn (archOfTarget target).csrs P g st.mach.functions.val[g]) :
    ∀ g (hg : g < st.mach.functions.val.length), ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction)
      (x : RFx), st.low.functions.val[g]? = some lf ∧ x.f = lf.ssa ∧
      x.mf = st.mach.functions.val[g] ∧ Fits (absFx x (archOfTarget target)) P g ∧
      checkFunc (absFx x (archOfTarget target)) st.low.atom_table.val
        (st.low.functions.val.map (·.ssa)) = true := by
  obtain ⟨mc, -, strict⟩ := spec.strictChecked hc linear
  exact program_fits_of_check strict hin

end BeamcProofs.Sim.F0.CertBridge
