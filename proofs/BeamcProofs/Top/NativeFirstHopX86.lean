import BeamcProofs.Top.NativeOpFacts
import BeamcProofs.Refine.Compose

/-!
# The first hop of any program on x86-64 (`nativeMachEv`)

`x86FirstHop` with the running plans of `runningPlan_of` and the dispatch `x86Other`: every op
starts a block (`start` is everywhere true: the narrow build's steps are one op each), labels are
merged into the next op's block, and the invariant is `GuardAhead`: every `MachEv` path from the
state ends at guarded states (`guardAhead_of_machSim`, from the second hop).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}

/-- The first hop's invariant: every `MachEv` path from the state ends guarded. -/
abbrev X86Ahead (mabi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) : State W → Prop :=
  GuardAhead (MachEvStep Arch.x86 mabi prog tbl runtime) (Guard Arch.x86 mabi prog tbl)

/-- **The running plans of any program** (`runningPlan_of` with the dispatch). -/
theorem x86RunningPlan {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0)
    (growLane : ∀ (ms : State W) (x : X86St) fr, prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      IsaMachEvRelX86 mabi prog ms x → ∃ n u off, QuietN (x86LTSR code relocs) abi reds costs n x u ∧
        RelocAtX86 relocs off (sym .grow) ∧ u.pc = externPc off ∧ X86RtEnter prog [10] ms u)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u) :
    RunningPlan code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true)
      (X86Ahead mabi prog tbl runtime) :=
  runningPlan_of (fun ha e => GuardAhead.step ha e)
    (fun ha e => ha _ _ _ (RelSeg.cons e (.nil _)))
    (fun f pc l h => by
      obtain ⟨ops, fn, hop⟩ := opAt_split h
      exact (F.layout f ops fn).label pc l hop)
    (fun f pc l h => D.next f pc _ h (by unfold DepthKeeping; simp))
    (fun _ _ _ _ _ => rfl)
    (fun running pending rel top facts _ hw hinv guard nl =>
      x86Other quiet pcOf D P (fun _ _ => rfl) F hthunk noExit restart growLane leaSym running
        pending hw rel top facts hinv guard nl)

/-- **The first hop of any program on x86-64**: the ranked simulation of the blocks, from ENC-IN's
op facts (`X86OpFacts`, `x86OpFacts_of_encIn`), the linear check's `FrameDepth` / `PinnedSafe`,
THUNK-RETURN, and the named lanes (E4 grow call, ISA-DATA-RELOC `LeaSym`). -/
noncomputable def x86FirstHopNative {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0)
    (growLane : ∀ (ms : State W) (x : X86St) fr, prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      IsaMachEvRelX86 mabi prog ms x → ∃ n u off, QuietN (x86LTSR code relocs) abi reds costs n x u ∧
        RelocAtX86 relocs off (sym .grow) ∧ u.pc = externPc off ∧ X86RtEnter prog [10] ms u)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms)
    (noSite : costs ret = none) :
    RankedSimulationRel (X86Edge code relocs abi runtime reds costs) (EventFinal abi)
      (MachEvStep Arch.x86 mabi prog tbl runtime) (EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (Guard Arch.x86 mabi prog tbl) :=
  x86FirstHop (start := fun _ _ => true) (X86Ahead mabi prog tbl runtime)
    (fun ha e => GuardAhead.step ha e)
    (x86RunningPlan quiet pcOf D P F hthunk noExit restart growLane leaSym) quiet land landOk pcOf
    noSite F.trapNoSite

end BeamcProofs.Top
