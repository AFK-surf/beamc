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

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top

/-- **`BACKEND-COMPOSE`** on linux-x86_64. -/
theorem compose_all : Stmt.compose := by
  intro World prod raw witness st img obj model funs bootRet literals run parts env agrees coherent litRun
  -- R2c-b: the source unwraps `erlang:apply/2,3` by the runtime's names, the loaded table
  -- (`env.interned`, `env.loads`); no F0 builtin and no program export is apply there
  have rt : model.runtime.atomNames = model.link.names :=
    BeamcProofs.Spec.RuntimeAtomsAgree.names env.interned
  have names : model.link.names = st.core.atom_table.val :=
    env.loads.trans (agrees.2.2.2.1.trans (imageAtoms_all prod raw .LinuxX86_64 witness st img certifiedMode run))
  have spec := run
  obtain ⟨_, _, _, compiled, -, -⟩ := spec
  have low := lowOf_atoms_of_compileSpec compiled certified_certifiedMode
  exact ComposeX86.compose_x86_first run parts env agrees coherent litRun
    (fun i inst ret pio litSees =>
      machSimAtBoot_glc run inst parts.lowLinks (bifTable_of_loads env run agrees) litSees pio ret
        (entryNoRow_of_run run agrees env.booting.2)
        (f0ApplyFree_of_table pio.atomName (rt.trans env.loads))
        (exportsApplyFree_of_compileSpec compiled certified_certifiedMode parts.lowLinks
          (rt.trans (names.trans low.symm))))

end BeamcProofs.Top.General
