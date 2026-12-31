/-
# The narrow hop on the states reachable from boot, with the guard the first hop lands on

K2's composition asks the second hop's guard of every related state (`composeAt`): the call-site
guard, `WKAt`, the stack chain at a runtime call ahead (`ChainHereF`), and that the heap outside
the young generation and the off-heap binaries are in memory (`OffInMem ∧ BinsInMem`, the landing's
`InMem`). The last is a fact of the run, not of the instruction at hand: it holds along every path
from boot (`MachEv.reach_mem`, V2) when each state writes only writable bytes (`w`,
`narrow_stepWritesKeep`). So the hop is restricted to the states reachable from the boot state
(`RankedSimulationRel.reachFrom`), whose related states each carry a path from boot.
-/
import BeamcProofs.Sim.F0.NarrowWK
import BeamcProofs.Sim.BinsKeep
import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Sim.LimitKeep
import BeamcProofs.Refine.ReachFrom

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0

variable {W : Type}

/-- **Along a run, the heap outside the young generation, the binaries and the overflow x
registers stay in memory and separated** (`relSeg_mem` with `XExtraSep` carried out): a joint
induction, each step taking the separations of the state it leaves (`machEvStep_off` / `_bins` /
`_xsep`). -/
theorem relSeg_inMem {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {a c : MachEv.State W} {n : Nat} {tr}
    (seg : BeamcProofs.Top.RelSeg (MachEvStep arch abi prog tbl runtime) a n tr c)
    (w : ∀ u k tr', BeamcProofs.Top.RelSeg (MachEvStep arch abi prog tbl runtime) a k tr' u →
      OffSeparated abi prog u → BinsSeparated abi u → XExtraSep abi prog u →
        StepWritesKeep arch abi prog u)
    (ho : OffInMem prog a ∧ OffSeparated abi prog a) (hb : BinsInMem a ∧ BinsSeparated abi a)
    (hx : XExtraSep abi prog a) : InMem abi prog c := by
  induction seg with
  | nil => exact ⟨ho, hb, hx⟩
  | cons e rest ih =>
    have k0 := w _ 0 [] (.nil _) ho.2 hb.2 hx
    exact ih (fun u k tr' r => w u (k + 1) _ (.cons e r))
      (machEvStep_off e k0 ho hx) (machEvStep_bins e k0 hb hx) (machEvStep_xsep e k0 hb.2 hx)

/-- **From boot**, `InMem` holds at every state of a run whose states write only writable bytes
given their separations (`w`). -/
theorem reach_inMem {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {f : Nat} {s0 c : MachEv.State W} {n : Nat} {tr}
    (init : Init arch abi prog f s0)
    (seg : BeamcProofs.Top.RelSeg (MachEvStep arch abi prog tbl runtime) s0 n tr c)
    (w : ∀ u k tr', BeamcProofs.Top.RelSeg (MachEvStep arch abi prog tbl runtime) s0 k tr' u →
      OffSeparated abi prog u → BinsSeparated abi u → XExtraSep abi prog u →
        StepWritesKeep arch abi prog u) :
    InMem abi prog c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, om, os, bm, bsp, hx⟩ := init
  exact relSeg_inMem seg w ⟨om, os⟩ ⟨bm, bsp⟩ hx

/-- **`machSim`, narrow, on the states reachable from boot**: a ranked simulation of `MachEv` into
the resumed lowered program, related at the boot state and the initial source state with nothing
owed, whose related states satisfy the call-site guard, `WKAt`, the stack chain at a runtime call
ahead, and `OffInMem ∧ BinsInMem`. -/
theorem machSim_narrow_lc {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (chk : Checked W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e funIndex = some code)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          WKAt arch abi prog m ∧
          ChainHereF arch prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          (OffInMem prog m ∧ OffSeparated abi prog m) ∧ (BinsInMem m ∧ BinsSeparated abi m) ∧
            XExtraSep abi prog m := by
  obtain ⟨hop, start, wk⟩ := machSim_narrow_wk (runtime := runtime) archOk abiOk real
    xretNotEntry chk xretNe linked applyFree exportsFree init hfc boot one safe
  refine ⟨hop.reachFrom s0, RankedSimulationRel.reachFrom_start start, fun related => ?_⟩
  obtain ⟨g, w, c⟩ := wk (RankedSimulationRel.reachFrom_related related)
  obtain ⟨k, tr, path⟩ := RankedSimulationRel.reachFrom_reach related
  obtain ⟨om, bm, xs⟩ := reach_inMem init path fun u k tr' r os bs xs =>
    narrow_stepWritesKeep (runtime := runtime) archOk abiOk real xretNotEntry chk xretNe
      linked applyFree exportsFree init hfc boot one safe u k tr' r os bs xs
  exact ⟨g, w, c, om, bm, xs⟩

/-- **`machSim`, narrow, live, on the states reachable from boot**: the live hop (`f0_hop_liveT`,
`TraceReprTotal`) restricted to the states reachable from the boot state. Its related states
satisfy the call-site guard, `WKAt`, the stack chain at a runtime call ahead, `OffInMem ∧
BinsInMem`, and are in flight on the live hop (`HopFlight` with the permitted stops `MidStop`:
`flight_landing` gives `LandingVal` there); a related state that neither steps, nor ends, nor is
at a permitted middle terminal is matched by a stuck lowered run. -/
theorem machSim_narrow_live_lc {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (chk : Checked W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e funIndex = some code)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (traces : TraceReprTotal abi)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          WKAt arch abi prog m ∧
          ChainHereF arch prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          PreAt arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m ∧
          (OffInMem prog m ∧ OffSeparated abi prog m) ∧ (BinsInMem m ∧ BinsSeparated abi m) ∧
          XExtraSep abi prog m ∧ LimitOk abi m ∧
          ∃ r, HopFlight arch abi prog cert (s0.m.regs arch.spReg) thunkOf unpack exportOf runtime
            code (MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)) r m s owed) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) m last final) →
        ¬ MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
        ∃ n trace s', BeamcProofs.Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime code))
          s n trace s' ∧ FullSsa.step runtime code s' = .stuck := by
  obtain ⟨hop, start, wk, inFlight, dead⟩ :=
    f0_hop_live_wkT (runtime := runtime)
      (hopOkT_of_checked archOk abiOk xretNotEntry chk xretNe linked) applyFree exportsFree traces
      (frameEnterTotal_of real chk.fits) init hfc boot one safe
  refine ⟨hop.reachFrom s0, RankedSimulationRel.reachFrom_start start, fun related => ?_,
    fun related => dead (RankedSimulationRel.reachFrom_related related)⟩
  obtain ⟨g, w, c, pa⟩ := wk (RankedSimulationRel.reachFrom_related related)
  obtain ⟨k, tr, path⟩ := RankedSimulationRel.reachFrom_reach related
  obtain ⟨om, bm, xs⟩ := reach_inMem init path fun u k tr' r os bs xs =>
    narrow_stepWritesKeep (runtime := runtime) archOk abiOk real xretNotEntry chk xretNe
      linked applyFree exportsFree init hfc boot one safe u k tr' r os bs xs
  have lim := MachEv.reach_limitOk (abiTable_rowKeepsLimit arch thunkOf unpack exportOf) init path
    (narrow_stepWritesKeep (runtime := runtime) archOk abiOk real xretNotEntry chk xretNe
      linked applyFree exportsFree init hfc boot one safe)
  exact ⟨g, w, c, pa, om, bm, xs, lim, inFlight (RankedSimulationRel.reachFrom_related related)⟩

end BeamcProofs.Sim.F0.Narrow
