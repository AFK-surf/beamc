/-
# `w` for the certified narrow build: every reachable state's writes may be written

`MachEv.reach_mem` (V2) keeps `OffInMem ∧ OffSeparated` along a `MachEv` path when each state of
it, separated, satisfies `StepWritesKeep` (its `w`). For a strictly checked program (`Checked`,
the premises of `machSim_narrow`) this file gives `w` for every state a `MachEv` path from the
boot state reaches:

* every state the narrow hop relates satisfies `WKAt` (`f0_hopT_wk`: the templates carry it in
  flight — a covered `Store` writes a frame slot or a `ctx` x register (`moveOk_localWritesKeep`),
  a runtime call's return address lies in the process stack (`CallSiteOk`), a nonzero
  `FrameEnter` claims a frame below SP inside the stack, every other op writes nothing);
* every state a path from the boot state reaches is related (`RankedSimulationRel.replay`).
-/
import BeamcProofs.Sim.F0.Narrow

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0

variable {W : Type}

/-- **`machSim`, narrow, with `WKAt`**: the hop of `machSim_narrow`, whose related states also
satisfy `WKAt`. -/
theorem machSim_narrow_wk {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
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
          ChainHereF arch prog (abiTable (W := W) arch thunkOf unpack exportOf) m :=
  let ⟨hop, start, wk⟩ := f0_hopT_wk (hopOkT_of_checked archOk abiOk xretNotEntry chk xretNe linked) applyFree exportsFree
    (frameEnterTotal_of real chk.fits) init hfc boot one safe
  ⟨hop, start, fun related => ⟨(wk related).1, (wk related).2.1, (wk related).2.2.1⟩⟩

/-- Every `MachEv` edge keeps `CtxApart`: none moves `ctx` or the stack bounds (a runtime row by
`RowSat`). -/
theorem ctxApart_step {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (h : CtxApart abi s) : CtxApart abi s' := by
  cases e with
  | rtCall _ _ _ sat =>
    obtain ⟨-, -, top, lo, -, -, -, -, addr, -⟩ := sat
    intro f hf
    rw [addr, top, lo]
    exact h f hf
  | _ => exact h

/-- `CtxApart` along a `MachEv` path. -/
theorem ctxApart_relSeg {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {a c : MachEv.State W} {k : Nat} {tr : Trace}
    (path : RelSeg (MachEvStep arch abi prog tbl runtime) a k tr c) (h : CtxApart abi a) :
    CtxApart abi c := by
  induction path with
  | nil => exact h
  | cons e _ ih => exact ih (ctxApart_step e h)

/-- **`w` for the certified narrow build** (the `w` of `MachEv.reach_mem`): every state a
`MachEv` path from the boot state reaches satisfies `StepWritesKeep` when its off-heap words are
separated (`CtxApart` holds along the path from `Init`'s `Separated`). -/
theorem narrow_stepWritesKeep {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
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
    ∀ u k tr', RelSeg (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
        runtime) s0 k tr' u →
      OffSeparated abi prog u → BinsSeparated abi u → XExtraSep abi prog u →
        StepWritesKeep arch abi prog u := by
  intro u k tr' path os bs xs
  obtain ⟨hop, start, wk⟩ := machSim_narrow_wk (runtime := runtime) archOk abiOk real
    xretNotEntry chk xretNe linked applyFree exportsFree init hfc boot one safe
  obtain ⟨_, _, _, _, _, related, _⟩ := hop.replay path start
  have sep0 : Separated arch abi s0 := init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact (wk related).2.1.1 (ctxApart_relSeg path sep0.ctxApart) os bs xs

/-- **The store shape on every reachable state** of the certified narrow build: a `Store` at the
state's op writes a frame slot below the save area (base SP, `SlotIn`) or a `ctx` x register, and
the op is no `DivRem` (`FrameChainX86` keeps the return-address slots from it, with the frame
link). -/
theorem narrow_storeShape {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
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
    ∀ u k tr', RelSeg (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
        runtime) s0 k tr' u → StoreShapeAt arch abi prog u := by
  intro u k tr' path
  obtain ⟨hop, start, wk⟩ := machSim_narrow_wk (runtime := runtime) archOk abiOk real
    xretNotEntry chk xretNe linked applyFree exportsFree init hfc boot one safe
  obtain ⟨_, _, _, _, _, related, _⟩ := hop.replay path start
  exact (wk related).2.1.2

/-- **The stack chain at every reachable runtime call** of the certified narrow build (x86-64): when
the next op past `Label`s is a runtime call other than `grow`, there are no caller frames and the
word just above the set-up frame holds the boot return address (K2's `ChainHere`, via G4-try's
`ChainAt`). -/
theorem narrow_chainHere {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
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
    ∀ u k tr', RelSeg (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
        runtime) s0 k tr' u →
      ChainHereF arch prog (abiTable (W := W) arch thunkOf unpack exportOf) u := by
  intro u k tr' path
  obtain ⟨hop, start, wk⟩ := machSim_narrow_wk (runtime := runtime) archOk abiOk real
    xretNotEntry chk xretNe linked applyFree exportsFree init hfc boot one safe
  obtain ⟨_, _, _, _, _, related, _⟩ := hop.replay path start
  exact (wk related).2.2

end BeamcProofs.Sim.F0.Narrow
