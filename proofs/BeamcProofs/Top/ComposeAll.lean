import BeamcProofs.Top.ComposeX86First
import BeamcProofs.Top.MachSimRunLC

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
  intro World prod raw witness st img obj model funs bootRet literals run parts env agrees coherent
  exact ComposeX86.compose_x86_first run parts env agrees coherent
    (fun i inst ret pio =>
      machSimAtBoot_glc run inst parts.lowLinks (bifTable_of_loads env run agrees) pio ret
        (entryNoRow_of_run run agrees env.booting.2))

end BeamcProofs.Top.General
