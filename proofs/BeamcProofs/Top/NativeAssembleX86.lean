import BeamcProofs.Top.NativeMachEvX86
import BeamcProofs.Top.NativeLayoutX86
import BeamcProofs.Top.ProgOfImageInstX86
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.Top.NativeMarksX86

/-!
# The x86-64 conclusion of a certified run at `instX86` (owner K2)

`nativeMachEvConcl_x86_certified`: `NativeMachEvConcl` for a run whose `finish_checked` (certified
build) wrote `final`, with the instance `instX86` over the validated encoding `out` / `w` / step
addresses `steps` that `finish_checked_ok` reads off it, and the image `img = Image.ofProgram final`.
The instance is `InstanceOf` by `instX86Layout_of_finish`; the engine's inputs are named, each with
its owner (12-13 ruling table):

* `xretNotEntry` / `xretNe`: V1b `entry_points`;
* `frameFits`: Front B `frameFits_of_compileSpec` (over #1363);
* `F`: `x86OpFacts_instX86` (K2) moved onto `obj` by `X86OpFacts.prefix` (Front B);
* THUNK-RETURN from the statement's premise at the instance's `ProgOfImage` (`progOf`, LV);
* `landOk`: V2 `reach_mem` with P1's `w`; `ahead`: V2 `guardAhead_of_machSim`;
* `bootBins` / `limit16`: G1 (V5); `D` / `P` / `leaSym` / `noExit` / `noSite` / `exports`: the engine's
  per-program facts.
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top

/-- **The x86-64 conclusion of a certified run.** -/
theorem nativeMachEvConcl_x86_certified {World : Type} {obj : Image}
    {model : NativeModel (x86LTSR obj.text obj.relocs).St World} {st : Stages}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : Mem}
    {E : Type} {ends : BeamcCore.Orch.PipelineEnds E} {eR e1 : E}
    {final out : encode.CompiledProgram} {w : encode.EncodeWitness} {sites steps rets}
    {dep : Nat → Nat → Bool} {mask : Nat → Nat}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    -- the run (`CertifiedRun`'s `Finished` at the certified mode, read by `finish_checked_ok`)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok final, e1))
    (hv : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (sites, steps, rets)))
    (hfun : final.funcs = out.funcs)
    (boots : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length)
    (marks : model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
      literals obj.text.length bootRet.toNat)
    (thunks : ∀ (prog : Prog) (tbl : AbiTable World), ProgOfImage Arch.x86 obj literals bootRet prog tbl →
      ThunkReturnX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch)
    -- `ProgOfImage` at the instance (LV `instX86_progOfImage`): the finished image's fields,
    -- the object, and V1b's rows (P-B2, `walked`)
    (ht : out.target = .LinuxX86_64)
    (hsmaps : final.stack_maps = out.stack_maps) (hatoms : final.atom_table = out.atom_table)
    (hsyms : final.symbols = out.symbols)
    (agrees : DriverAgrees obj (Image.ofProgram final))
    (hP : EncodeVerify.EncodedRowsSound)
    (hW : ProgOfImageX86.WalkedRows st.mach out rets)
    -- named: the layout (V1b, Front B)
    (xretNotEntry : x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 (x86XRetAddr out)) = none)
    (xretNe : BitVec.ofNat 64 (x86XRetAddr out) ≠ 0)
    (frameFits : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.FrameFits
      Arch.x86)
    -- named: the engine's inputs at the instance
    (D : FrameDepth (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog dep)
    (P : PinnedSafe pinnedX86 (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog)
    (F : X86OpFacts obj.text obj.relocs obj.redsSites Sim.F0.AbiWitness.abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog bootRet.toNat mask
      reservedThunk OpFactsX86Cert.x86CalleeSym envOk symName xsym)
    (chain : ∀ ms, ReachX86 Sim.F0.AbiWitness.abiReal (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World) model.runtime ms →
      ∀ c, ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World).calleeAt (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog ms.func ms.m.pc = some c →
      ∃ entrySp, FrameChain Arch.x86 (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog entrySp ms ∧
        CurLink Arch.x86 (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog entrySp ms)
    (noExit : ∀ wd msgs e wd',
      ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World).signals
        wd msgs e wd' → e = none)
    (leaSym : ∀ (t : EventState X86St World) (ms : MachEv.State World) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world →
      IsaMachEvRelX86 Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog ms t.cpu →
      TopRet Sim.F0.AbiWitness.abiReal dep
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog ms →
      TopFacts dep (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog ms →
      Guard Arch.x86 Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World) ms →
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt
        ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
          obj.redsSites) (EventFinal model.abi) n t u ∧
        X86Exit obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text) obj.redsSites
          Sim.F0.AbiWitness.abiReal
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
          ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World)
          bootRet.toNat dep (fun _ _ => true) ms u)
    (landOk : ∀ {ms : MachEv.State World},
      ReachX86 Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World)
        model.runtime ms →
      OffInMemX86 (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog ms ∧
        MachEv.BinsInMem ms)
    (noSite : obj.redsSites bootRet.toNat = none)
    (exports : ∀ m f a e, obj.entries m f a = some e → ∃ g,
      machFuncOfExport st.mach m f a = some g ∧
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.funcAt
        (BitVec.ofNat 64 e) = some g ∧
      (BitVec.ofNat 64 e).toNat = e ∧
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.nparams g = a ∧
      a ≤ Arch.x86.cArgs.length)
    (limit16 : ∀ {x : X86St} {args process proc} {lo top : BitVec 64},
      BootEnteredCore Arch.x86 Sim.F0.AbiWitness.abiReal literals (x.r Arch.x86.ctxReg)
        (x.r Arch.x86.heapReg) (x.r Arch.x86.spReg) x.mem args process proc lo top →
      lo.toNat + Sim.F0.AbiWitness.abiReal.stackGuard + 16 ≤
        (ctxWord Sim.F0.AbiWitness.abiReal (bootView (W := World) (x.r Arch.x86.heapReg) x.mem proc
          lo top) .stackLimit).toNat)
    (bootBins : ∀ {x : X86St} {args : List FullVal} {process : Process World} {proc : Proc World}
      {lo top : BitVec 64} (g : Nat),
      BootEnteredCore Arch.x86 Sim.F0.AbiWitness.abiReal literals (x.r Arch.x86.ctxReg)
        (x.r Arch.x86.heapReg) (x.r Arch.x86.spReg) x.mem args process proc lo top →
      BinsInMem (x86BootState Sim.F0.AbiWitness.abiReal
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog g x proc lo top) ∧
        BinsSeparated Sim.F0.AbiWitness.abiReal (x86BootState Sim.F0.AbiWitness.abiReal
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog g x proc lo top))
    (ahead : ∀ call process s0,
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)) st call
        process s0 →
      X86Ahead Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World)
        model.runtime s0) :
    NativeMachEvConcl (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model .LinuxX86_64
      st (Image.ofProgram final) obj bootRet literals :=
  nativeMachEvConcl_x86_of (funs := funs)
    (instX86_instanceOf (instX86Layout_of_finish hfin hv hfun xretNotEntry xretNe frameFits))
    rfl rfl boots (codeQuietX86_of marks.quiet) D P F
    (thunks _ _ (ProgOfImageX86.instX86_progOfImage ht (certified_layout_same _ _ _ _ hv) hsmaps hatoms
      hfun hsyms agrees (EncInX86.narrowWit_of_certified hv)
      (ExportsX86Cert.xentries_of_certified hv) hP hW rfl)) chain noExit leaSym
    (returnLandingX86_of marks.landing rfl) landOk noSite exports limit16 bootBins ahead

end BeamcProofs.Top.General
