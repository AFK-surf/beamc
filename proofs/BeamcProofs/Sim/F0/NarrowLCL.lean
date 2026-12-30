/-
# `machSim`, narrow, live, with the landing value (G4-try, on P1's `machSim_narrow_live_lc`)

`machSim_narrow_live_lc`'s related states are in flight of the live hop (its last conjunct), so
`flight_landing` gives `LandingVal` there: with `ChainHereF` (K2's `ChainHere` through
`Sim/F0/Chain.lean`'s `chainHere_of_chainHereF`) this is K2's engine guard `GuardLC` together with
`WKAt`, `OffInMem` and `BinsInMem`.
-/
import BeamcProofs.Sim.F0.NarrowLC
import BeamcProofs.Sim.MachEvLanding

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0

variable {W : Type}

/-- **`machSim_narrow_live_lc` with the landing value**: every related state also satisfies
`LandingVal` (`flight_landing` on its flight). -/
theorem machSim_narrow_live_lcl {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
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
          XExtraSep abi prog m ∧ LimitOk abi m ∧ LandingVal arch abi prog m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) m last final) →
        ¬ MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
        ∃ n trace s', BeamcProofs.Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime code))
          s n trace s' ∧ FullSsa.step runtime code s' = .stuck := by
  obtain ⟨hop, start, rel, dead⟩ := machSim_narrow_live_lc (runtime := runtime) archOk abiOk real
    xretNotEntry chk xretNe linked applyFree exportsFree traces init hfc boot one safe
  exact ⟨hop, start, fun related =>
    let h := rel related
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, flight_landing h.2.2.2.2.2.2.2.2⟩, dead⟩

end BeamcProofs.Sim.F0.Narrow
