import BeamcProofs.Top.CutGuardX86
import BeamcProofs.Top.NativeStmtCutX86

/-!
# `composeCut_of`'s guard premise from the walk (K2, CUT-P-GUARD)

`GuardRunsX86` (`Top/NativeStmtCutX86.lean`, `composeCut_of`'s `hguard`) from `guardRuns_instX86`: every
premise of the encoding is a field of `EncodedRunX86`, the build's checks are the CUT run's. What is
left is `WalkX86`, LV's: the walk's facts and the landing value along the runs `GuardRunsX86` names.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutGuardX86

open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.RouteB.Checker (ReachFromM)
open BeamcProofs.RouteB.Checker.CutGuardOf
open BeamcProofs.RouteB.Checker.RunGuard
open BeamcProofs.Top.General

/-- **What the walk owes of a CUT run's instance `i` from `s0`**: `WalkFacts` at the running states, for
every depth table with `CodeStatic`, and the landing value at every state. -/
def WalkAt {World : Type} (i : MachEvInst) (runtime : Runtime World) (s0 : MachEv.State World) : Prop :=
  (∀ dep fl, CodeStatic i.prog (i.tbl World) dep fl →
    ∀ t, ReachFromM Arch.x86 abiReal i.prog (i.tbl World) runtime s0 t → t.outcome = .running →
      WalkFacts i.prog (i.tbl World) dep t) ∧
  ∀ t, ReachFromM Arch.x86 abiReal i.prog (i.tbl World) runtime s0 t →
    LandingVal Arch.x86 abiReal i.prog t

/-- **`WalkAt` at every boot state `GuardRunsX86` names**: of an exported call whose source is safe, at
an encoding the run finished, of a process in `Pr` (`composeCut_of`: those the model boots). -/
def WalkX86 {World : Type} (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (st : Stages) (bootRet : BitVec 64) (literals : ConstArea) (Pr : Process World → Prop) : Prop :=
  ∀ (final out : encode.CompiledProgram) (w : encode.EncodeWitness) sites steps rets,
    EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
    ∀ call process s0 (lowered : FullSsa.Program) point, Pr process →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
        model.link.dataAddr) st call process s0 →
      WalkAt (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
        model.link.dataAddr) model.runtime s0

/-- **`composeCut_of`'s `hguard`** at a CUT run, from what the walk owes. -/
theorem guardRunsX86_of_walk {World : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World} {bootRet : BitVec 64} {literals : ConstArea}
    {Pr : Process World → Prop}
    (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img)
    (walk : WalkX86 obj model st bootRet literals Pr) : GuardRunsX86 obj model st bootRet literals Pr := by
  obtain ⟨_, _, _, cs, -, -⟩ := run
  intro final out w sites steps rets enc call process s0 lowered point pr built entered safe boot
  have owed := walk final out w sites steps rets enc call process s0 lowered point pr built entered safe boot
  obtain ⟨f, named, init⟩ := boot.init
  exact guardRuns_instX86 cs certified_cutMode cutSwitch_cutMode enc.layout enc.text
    enc.stackMaps enc.agrees enc.landing enc.progOf
    (xentries_inst cs certified_cutMode cutSwitch_cutMode enc)
    (xentry_of_funcAt cs certified_cutMode cutSwitch_cutMode) (machFuncOfExport_lt named) init owed.1 owed.2

end BeamcProofs.Top.CutGuardX86
