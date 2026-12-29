import BeamcProofs.CertCheck.BootRegion
import BeamcProofs.CertCheck.ZonesIn

/-! # `ZonesIn` at boot: the entry's region facts hold in the machine's zones -/

namespace BeamcProofs.CertCheck.ZonesIn

open Aeneas Aeneas.Std
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Region
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **At boot**: the region facts hold in zones that are the machine's
(`entry_regionFacts_zonesOf`). -/
theorem entry_regionFacts_zonesIn {arch : Arch} {prog : Prog} {fn : Nat} {s : State W}
    (init : Init arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog fn s) {top : Nat}
    (htop : s.proc.youngLo.toNat ≤ top)
    (htop2 : top ≤ (ctxWord BeamcProofs.Sim.F0.AbiWitness.abiReal s .heapLimit).toNat)
    (hreg : (s.m.regs arch.heapReg).toNat ≤ top)
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (hsp : E.spEntry = s.m.regs arch.spReg) (hctx : E.ctx = s.proc.ctxAddr)
    (hroom : st.room = 0#i64) (htags : st.tags.val = []) (hcs : st.ctx_slots.val = [])
    (hlo0 : 0 ≤ st.stack_lo.val) (hhi : st.stack_hi.val ≤ arch.raPush) (hra : arch.raPush ≤ 8) :
    ∃ Zn : Zones, RegionFacts Zn E ρ st ∧
      ZonesAt arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog s Zn :=
  ⟨_, BeamcProofs.CertCheck.BootRegion.entry_regionFacts_zonesOf init htop htop2 hsp hctx hroom
    htags hcs hlo0 hhi hra, ⟨zonesIn_zonesOf, fun _ _ h =>
      heapView_heapZ (abi := BeamcProofs.Sim.F0.AbiWitness.abiReal) hreg h⟩⟩

end BeamcProofs.CertCheck.ZonesIn
