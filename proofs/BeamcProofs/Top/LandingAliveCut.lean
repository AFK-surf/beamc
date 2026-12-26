import BeamcProofs.Top.CutSelHop
import BeamcProofs.Top.LandingAlive

/-!
# A CUT x86-64 program reaches the return landing alive (`SCOPE-LANDING-PENDING`)

`landing_alive_x86_cut` is `landing_alive_x86` (`Top/LandingAlive.lean`) for the CUT build. Its
premises are `Stmt.endToEndCut`'s (`FixedModelCut`, and `FetchCommuteAtBoot`, which the CUT hops
use) and the same two more as there: the trusted `F0ArgKeepsExit` (`TCB-ORACLE`: a call an argument
row admits moves no fetched exit), which `Stmt.endToEndCut` does not have, and the hypothesis on the
start: no exit is fetched in the world the process starts in.
The hops are the CUT build's (`nativeMachEv_x86_cut`, `selHopX86_cut`); that no call site calls
`RecvPeek` or `RecvWait` comes from the validated encoding, which both builds have.
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top
open BeamcProofs.Top.CutHeapRow BeamcProofs.Top.CutSelHop

/-- **No call site has the row that may return with a fetched exit**, in every instance of a program
whose encoding the certified validator accepts. -/
theorem noPeek_of_encoded {World : Type} {obj : Image} {st : Stages} {bootRet : BitVec 64}
    {literals : ConstArea} {addrOf : String → Option (BitVec 64)}
    {final out : BeamcCore.Verify.encode.CompiledProgram} {w : BeamcCore.Verify.encode.EncodeWitness}
    {sites steps rets} (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    {img : Image} {i : MachEvInst} (inst : InstanceOf .LinuxX86_64 st img i) (g k : Nat) (c : Callee)
    (called : (i.tbl World).calleeAt i.prog g k = some c) : ((i.tbl World).row c).sem ≠ .recvPeek :=
  fun h => noRt_of_ops inst.funcs (no_recvPeek_op_of_layout enc.target enc.layout) g k
    (called.trans (congrArg some (abiTable_recvPeek h)))

/-- **Nor the row of a wait's poll** (`RowSem.recvWait`), which moves the world by a look: `certified_noWait` from the
validated encoding. -/
theorem noWait_of_encoded {World : Type} {obj : Image} {st : Stages} {bootRet : BitVec 64}
    {literals : ConstArea} {addrOf : String → Option (BitVec 64)}
    {final out : BeamcCore.Verify.encode.CompiledProgram} {w : BeamcCore.Verify.encode.EncodeWitness}
    {sites steps rets} (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    {img : Image} {i : MachEvInst} (inst : InstanceOf .LinuxX86_64 st img i) (g k : Nat) (c : Callee)
    (called : (i.tbl World).calleeAt i.prog g k = some c) : ((i.tbl World).row c).sem ≠ .recvWait :=
  fun h => noRt_of_ops inst.funcs (no_recvWait_op_of_layout enc.target enc.layout) g k
    (called.trans (congrArg some (abiTable_recvWait h)))

/-- **The landing of a CUT run is alive (x86-64; `SCOPE-LANDING-PENDING`)**: `landing_alive_x86` under
the CUT headline's premises (`Stmt.endToEndCut`) and the same two more (`argExit`, trusted; `fresh`). -/
theorem landing_alive_x86_cut {World : Type} {obj : Image}
    (model : NativeModel (X86StOf obj.text obj.relocs) World) (prod : Production)
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    {bootRet : BitVec 64} {literals : ConstArea}
    (fixed : FixedModelCut prod .LinuxX86_64) (env : LoadsImageX86 model obj.funs bootRet literals)
    (law : FetchCommuteAtBoot model)
    (ran : prod.driver raw .LinuxX86_64 witness = some obj)
    {source : LiftGuard.SourceProgram}
    (sourceOf : SourceOfModules model.link (prod.canonicalOrder raw) source)
    {call : Opt.FullPassSound.ExportedCall} {process : Process World}
    {native : EventState (X86StOf obj.text obj.relocs) World}
    (booted : model.boot obj call process native)
    (fresh : model.runtime.fetchedExit process.world = none)
    (argExit : F0ArgKeepsExit (fun n => model.link.names.getD n "") model.runtime)
    {start : FullMachine.State World} (entry : SourceBoot source call process start)
    (safe : SafeFrom (LiftGuard.sourceStep model.runtime source) start)
    {trace : Trace} {reached : EventState (X86StOf obj.text obj.relocs) World}
    (path : EventPath (NativeEdge (x86LTSR obj.text obj.relocs model.link.dataAddr)
      (x86RedsBackend obj.text) model obj) native trace reached)
    (landed : x86View.pc reached.cpu = bootRet.toNat) :
    ¬ model.abi.envEndAt reached.cpu reached.world .killed ∧
      ∃ last final, EventFinal model.abi reached last final := by
  -- the compilation behind the object, as in `endToEndCut_x86`
  obtain ⟨img, compiledImg, agrees⟩ := fixed.driverChecked raw witness obj ran
  obtain ⟨st, eR, extra, e1, spec, hextra, hfinish⟩ :=
    Orch.compileProgram_spec prod cutMode (prod.canonicalOrder raw) .LinuxX86_64 witness img compiledImg
  have run : CertifiedRunCut prod raw .LinuxX86_64 witness st img := ⟨eR, extra, e1, spec, hextra, hfinish⟩
  obtain ⟨names, -, ⟨obligations⟩⟩ :=
    openCut_all World prod raw witness st img obj model bootRet literals run agrees env
      (fun parts agrees coherent => composeCut_all World prod raw witness st img obj model obj.funs bootRet
        literals run parts env agrees coherent law)
  -- the source is safe, so the lowered program is
  obtain ⟨point, lowEntry, lowSafe⟩ :=
    lowBoot_of_source spec env.interned names obligations sourceOf booted entry safe
  -- the two hops through the machine, as in `composeCut_of`
  obtain ⟨final, out, w, sites, steps, rets, enc, inst, -, -, progOf, -, outer, boot, -, -, worlds⟩ :=
    nativeMachEv_x86_cut run (selStructX86_of_run run) (guardRunsX86_cut run env agrees law)
      (heapAheadX86_cut run env agrees law) (fun call _ native b => ⟨call, native, b⟩) agrees env.booting env.marks
      env.thunkReturn (litSeesOfRun_of_cut run agrees env.linkData env.litLoaded) env.arrivals
  have arr : model.runtime.ArrivalsOk (instX86 st (Image.ofProgram final) out w steps bootRet literals
      (directBifKey obj) model.link.dataAddr).prog.f0Adm := by
    rw [Prog.f0Adm_eq_link (names := model.link.names)
      (fun n => by rw [env.loads]; exact progOf.atomName n)]
    exact env.arrivals
  obtain ⟨s0, rel0, mb⟩ := boot call process native booted obligations.backend.lowered point
    obligations.backend.lowLinks lowEntry lowSafe
  obtain ⟨second, relH, guarded, -⟩ :=
    selHopX86_cut run obligations.backend.lowLinks env agrees law final out w sites steps rets enc call process s0 mb
      ⟨call, native, booted⟩ point lowEntry arr lowSafe
  exact landing_alive_of_hops env arr
    (argExit.of_names fun n => by rw [env.loads]; exact progOf.atomName n)
    (fun g k c called => ⟨noPeek_of_encoded enc inst g k c called, noWait_of_encoded enc inst g k c called⟩)
    outer worlds second guarded rel0 relH mb fresh path landed

end BeamcProofs.Top.General
