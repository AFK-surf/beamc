import BeamcProofs.Top.ComposeX86First
import BeamcProofs.Top.MachSimRunLC
import BeamcProofs.Top.ProgCheckedExports

/-!
# `compose_all : Stmt.compose` (`BACKEND-COMPOSE`, linux-x86_64)

The first hop is `nativeMachEv_all` (`compose_x86_first`), the second hop with the first hop's
guard is G4-try's `machSimAtBoot_glc` over LV's boot bridge: the run's lowered program is the
backend's (`parts.lowLinks`), the runtime's BIF table comes from the loader clause
(`bifTable_of_loads`), and the boot landing has no stack-map row (`entryNoRow_of_run`, the boot
landing past the text: `BootsAtExports`' strict bound).
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top

/-- **The second hop of a certified run**: in every instance of the run that the object describes and
that returns to the boot landing, `MachEv` refines the lowered program from the booted states, and
its related states satisfy the first hop's guard. -/
theorem machSimAtBoot_ofRun {World : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text)
      model x86Block st img obj (linkExternal model.link))
    (env : LoadsImageX86 model funs bootRet literals) (agrees : DriverAgrees obj img)
    (i : MachEvInst) (inst : InstanceOf .LinuxX86_64 st img i) (ret : i.prog.entryRet = bootRet)
    (pio : ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World)) (litSees : LitSees st i.prog) :
    ComposeX86.MachSimAtBoot i (GuardLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj)) st
      model.runtime parts.lowered := by
  -- R2c-b: the source unwraps `erlang:apply/2,3` by the runtime's names, the loaded table
  -- (`env.interned`, `env.loads`); no F0 builtin and no program export is apply there
  have rt : model.runtime.atomNames = model.link.names :=
    BeamcProofs.Spec.RuntimeAtomsAgree.names env.interned
  have names : model.link.names = st.core.atom_table.val :=
    env.loads.trans (agrees.2.2.2.1.trans (imageAtoms_all prod raw .LinuxX86_64 witness st img certifiedMode run))
  have spec := run
  obtain ⟨_, _, _, compiled, -, -⟩ := spec
  have low := lowOf_atoms_of_compileSpec compiled certified_certifiedMode
  exact machSimAtBoot_glc run inst parts.lowLinks (bifTable_of_loads env run agrees) litSees pio ret
    (entryNoRow_of_run run agrees env.booting.2)
    (f0ApplyFree_of_table pio.atomName (rt.trans env.loads))
    (exportsApplyFree_of_compileSpec compiled certified_certifiedMode parts.lowLinks
      (rt.trans (names.trans low.symm)))

/-- **`BACKEND-COMPOSE`** on linux-x86_64. -/
theorem compose_all : Stmt.compose := by
  intro World prod raw witness st img obj model funs bootRet literals run parts env agrees coherent litRun
  exact ComposeX86.compose_x86_first run parts env agrees coherent litRun
    (machSimAtBoot_ofRun run parts env agrees)

end BeamcProofs.Top.General
