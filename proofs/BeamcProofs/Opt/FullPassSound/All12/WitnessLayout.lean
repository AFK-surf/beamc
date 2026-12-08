import BeamcProofs.Sim.SsaToMach.FullTrace

namespace BeamcProofs.Opt.FullPassSound

/-- Placement for witnesses that keep every SSA value in its corresponding register. -/
def witnessRegisterPlacement : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

end BeamcProofs.Opt.FullPassSound
