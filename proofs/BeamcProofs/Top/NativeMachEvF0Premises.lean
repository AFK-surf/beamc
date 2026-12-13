import BeamcProofs.Top.NativeStmtX86
import BeamcProofs.Top.LoadsImageWitness

/-!
# The program-independent premises of `Stmt.nativeMachEv` hold together on the F0 object (K2)

`nativeMachEv_premises_f0`: on the real F0 object (`objF0`), one native model satisfies at once
every program-independent premise of `Stmt.nativeMachEv` (x86-64): `Coherent`, `BootsAtExports`,
`MarksRuntime`, the runtime's atom names (`loads`), its BIF table (`OtpBifTableN`, from
`LoadsImage.bifTable`) and THUNK-RETURN. They are the fields of D4's `loadsImage_f0_x86`; its one
premise, THUNK-RETURN on `objF0`, is the R10 witness (G4-try), after which this has none.
-/

namespace BeamcProofs.Top.General

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top
open BeamcProofs.Top.LoadsImageWitness (modelF0 bootRetBV noLiterals)
open BeamcProofs.Top.F0.RunData (objF0)

/-- **`Stmt.nativeMachEv`'s program-independent premises, all at once, on F0** (x86-64). -/
theorem nativeMachEv_premises_f0
    (thunks : ThunkReturnAllX86 (obj := objF0) modelF0 bootRetBV noLiterals) :
    ∃ (World : Type) (model : NativeModel (x86LTSR objF0.text objF0.relocs).St World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : Mem),
      model.Coherent ∧
      model.BootsAtExports (x86RedsBackend objF0.text).pc x86BootRet funs bootRet
        (fun _ args process s =>
          BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
        objF0.text.length ∧
      model.MarksRuntime x86View (RelocAtX86 objF0.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
        literals objF0.text.length bootRet.toNat ∧
      model.link.names = objF0.atoms ∧
      Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN model.link model.link.names ∧
      ThunkReturnAllX86 model bootRet literals := by
  obtain ⟨World, model, funs, bootRet, literals, env⟩ := LoadsImageWitness.loadsImage_f0_x86 thunks
  exact ⟨World, model, funs, bootRet, literals, env.coherent, env.booting, env.marks, env.loads,
    env.otpBifTableN, env.thunkReturn⟩

end BeamcProofs.Top.General
