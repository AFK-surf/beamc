import BeamcProofs.Top.ComposeX86Narrow
import BeamcProofs.Top.NativeStmtX86

/-!
# `BACKEND-COMPOSE` on linux-x86_64 with the first hop proved (K2)

`compose_x86_first`: `Stmt.compose`'s conclusion for one run from `Stmt.compose`'s antecedents and
the second hop alone. The first hop (`native` of `compose_x86_narrow`) is `nativeMachEv_all`, read
off the headline's loader clause (`LoadsImageX86`: `booting`, `marks`, `loads`, the BIF table,
THUNK-RETURN). Its boot clause is owed only from an entry of the lowered program the lowered
program is safe from, which is where `compose_x86_narrow` reads it (`parts.lowLinks`). The guard is
the first hop's, `GuardLC` over the object's stack-map rows: the second hop (`mach`) must give it
on its related states (boot bridge: LV; `GuardLC`: G4-try).
-/

namespace BeamcProofs.Top.ComposeX86

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General

/-- **`Stmt.compose`'s conclusion for one run, given the second hop**: the first hop is
`nativeMachEv_all`. -/
theorem compose_x86_first {World : Type} {obj : Image} {st : Stages} {prod : Production}
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness} {img : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block
      st img obj (linkExternal model.link))
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    (env : LoadsImageX86 model funs bootRet literals)
    (agrees : DriverAgrees obj img) (coherent : model.Coherent)
    (litRun : LitSeesOfRun st model.link.dataAddr literals)
    (mach : ∀ i : MachEvInst, InstanceOf .LinuxX86_64 st img i → i.prog.entryRet = bootRet →
      ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) → LitSees st i.prog →
      MachSimAtBoot i (GuardLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj)) st
        model.runtime parts.lowered) :
    BackendSim (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj parts.lowered :=
  compose_x86_narrow run parts
    (fun i => GuardLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj)) env agrees coherent
    (fun booting marks => by
      obtain ⟨i, inst, ret, -, progOf, litSees, outer, boot, local_, -⟩ :=
        nativeMachEv_all World obj model prod raw witness st img funs bootRet literals run agrees
          coherent booting marks env.loads env.otpBifTableN env.interned env.thunkReturn litRun env.arrivals
      exact ⟨i, inst, ret, progOf, litSees, outer, boot, local_⟩)
    mach env.arrivals env.loads

end BeamcProofs.Top.ComposeX86
