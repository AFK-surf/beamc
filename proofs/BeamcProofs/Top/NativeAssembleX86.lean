import BeamcProofs.Top.NativeMachEvX86
import BeamcProofs.Top.NativeLayoutX86
import BeamcProofs.Top.ProgOfImageInstX86
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.Top.NativeMarksX86
import BeamcProofs.Top.NativePrefixWireX86

/-!
# The x86-64 conclusion of a certified run at `instX86` (owner K2)

`nativeMachEvConcl_x86_certified`: `NativeMachEvConclFor` at `instX86` under the first hop's guard `GuardHopLC`, for a run whose `finish_checked` (certified
build) wrote `final`, with the instance `instX86` over the validated encoding `out` / `w` / step
addresses `steps` that `finish_checked_ok` reads off it, and the image `img = Image.ofProgram final`.
The instance is `InstanceOf` by `instX86Layout_of_finish`; the engine's inputs are named, each with
its owner (12-13 ruling table):

* `xretNotEntry` / `xretNe`: V1b `entry_points`;
* `frameFits`: Front B `frameFits_of_compileSpec` (over #1363);
* `F`: `x86OpFacts_instX86` (K2) on the image's text; the engine runs there and Front B's
  `PrefixX86.nativeMachEvConcl_prefix` moves the conclusion to the object's text `code ++ pad`;
* THUNK-RETURN from the statement's premise at the instance's `ProgOfImage` (`progOf`, LV);
* `ahead`: V2 `guardAhead_of_machSim`; the landing's heap in memory is in the guard (`InMem`, second hop);
* `limit16`: G1 (V5); the boot's bins are G1's `binsMem` / `binsSep`, kept by the x-entry's shift
  (`x86BootState_init`);
* `exports`: Front B `exports_of_finish` with `paramsFit` (main's strict checker);
* `D` / `P` / `leaSym` / `noSite`: the engine's
  per-program facts.
-/

namespace BeamcProofs.Top.General

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top

/-- **The x86-64 conclusion of a certified run**, under the first hop's own guard `GuardHopLC` (the
headline's `GuardLC` gives it, `GuardHopLC.of_guardLC`; a CUT run has `GuardHopLC` only). -/
theorem nativeMachEvConcl_x86_certified {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World} {st : Stages}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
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
      ThunkReturnX86 obj.text obj.relocs model.link.dataAddr model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch (objRows Arch.x86 obj))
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
    (frameFits : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog.FrameFits
      Arch.x86)
    -- named: the engine's inputs at the instance
    (D : FrameDepth (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog dep)
    (P : PinnedSafe pinnedX86Cut (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog)
    (F : X86OpFacts (Image.ofProgram final).text (Image.ofProgram final).relocs obj.redsSites Sim.F0.AbiWitness.abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog bootRet.toNat mask
      reservedThunk OpFactsX86Cert.x86CalleeSym envOk symName xsym)
    (leaSym : ∀ (t : EventState X86St World) (ms : MachEv.State World) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world →
      IsaMachEvRelX86 Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog ms t.cpu →
      TopRet Sim.F0.AbiWitness.abiReal dep
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog ms →
      TopFacts dep (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog ms →
      Guard Arch.x86 Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).tbl World) ms →
      HeapRegOk Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog ms →
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog.opAt
        ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge (Image.ofProgram final).text (Image.ofProgram final).relocs model.link.dataAddr model.abi
          model.runtime (x86RedsBackend (Image.ofProgram final).text) obj.redsSites)
          (EventFinal model.abi) n t u ∧
        X86Exit (Image.ofProgram final).text (Image.ofProgram final).relocs model.link.dataAddr model.abi model.runtime
          (x86RedsBackend (Image.ofProgram final).text) obj.redsSites
          Sim.F0.AbiWitness.abiReal
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
          ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).tbl World)
          bootRet.toNat dep (fun _ _ => true) ms u)
    (noSite : obj.redsSites bootRet.toNat = none)
    -- the selected program's functions take at most `CTX_X_MAX_ARGS` parameters (the strict
    -- checker's check 64, `CertBridge.nparams_le_max_of_strict`)
    (paramsFit : ∀ (g : Nat) (fn : mach.PhysMachFunction), st.mach.functions.val[g]? = some fn → fn.nparams.val ≤ 256)
    -- every safepoint row names its function's saved-CSR mask (R-GC-CSR (c), cert reason 71)
    (csrRows : ProgOfImageX86.CsrMaskRows st.mach)
    (limit16 : ∀ {x : X86St} {args process proc} {lo top : BitVec 64},
      BootEnteredCore Arch.x86 Sim.F0.AbiWitness.abiReal literals (x.r Arch.x86.ctxReg)
        (x.r Arch.x86.heapReg) (x.r Arch.x86.spReg) x.mem args process proc lo top →
      lo.toNat + Sim.F0.AbiWitness.abiReal.stackGuard + 16 ≤
        (ctxWord Sim.F0.AbiWitness.abiReal (bootView (W := World) (x.r Arch.x86.heapReg) x.mem proc
          lo top) .stackLimit).toNat)
    -- SIGNAL-FETCH-COMMUTE, message half (`NO-EXIT-SIGNAL`, false for hello, + `FETCH-LOCAL`)
    (arr : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names))
    (ahead : ∀ call process s0 (lowered : FullSsa.Program) point,
      (∃ native, model.boot obj call process native) →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr) st call
        process s0 →
      X86Ahead Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).tbl World)
        model.runtime s0)
    (heapAhead : ∀ call process s0 (lowered : FullSsa.Program) point,
      (∃ native, model.boot obj call process native) →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr) st call
        process s0 →
      X86HeapAhead Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).tbl World)
        model.runtime s0)
    (litSees : LitSees st
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog) :
    NativeMachEvConclFor (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model .LinuxX86_64
      st (Image.ofProgram final) obj bootRet literals
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr)
      (fun i => GuardHopLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj))
      (StartX86 (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr)
        model.runtime literals bootRet) := by
  have bifKeys : directBifKey obj = directBifKeyOf st.mach.atom_table.val := by
    obtain ⟨a, b, e, hm⟩ :=
      Orch.verify_encoded_layout_meta st.mach out w _ (certified_layout_same _ _ _ _ hv)
    have hout := EncodeVerify.Atoms.check_atoms_sound st.mach out (Orch.meta_check_atoms st.mach out a b e hm)
    have hobj : obj.atoms = st.mach.atom_table.val := by
      rw [agrees.2.2.2.1, ← hout, ← hatoms]
      simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram]
    funext key
    unfold directBifKey
    rw [hobj]
  have progOf := ProgOfImageX86.instX86_progOfImage (W := World) (bootRet := bootRet)
    (literals := literals) (dataAddr := model.link.dataAddr) ht (certified_layout_same _ _ _ _ hv) hsmaps
    hatoms hfun hsyms agrees (EncInX86.narrowWit_of_certified hv)
    (ExportsX86Cert.xentries_of_certified hv) hP hW csrRows frameFits rfl
  obtain ⟨⟨pad, hpad⟩, -, hent, -, extra, hrel, hextra, -, -⟩ := agrees
  have exports : ∀ m f a e, obj.entries m f a = some e → ∃ g,
      machFuncOfExport st.mach m f a = some g ∧
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog.funcAt
        (BitVec.ofNat 64 e) = some g ∧
      (BitVec.ofNat 64 e).toNat = e ∧
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog.nparams g = a ∧
      a ≤ 256 := by
    intro m f a e he
    rw [hent] at he
    obtain ⟨g, h1, h2, h3, h4⟩ := FinishExports.exports_of_finish _ _ _ _ _ _ hfin hfun m f a e he
    refine ⟨g, h1, h2, h3, h4, ?_⟩
    cases hg : st.mach.functions.val[g]? with
    | none => rw [hg] at h4; simp at h4; subst h4; decide
    | some fn =>
      rw [hg] at h4; simp at h4; rw [← h4]
      exact paramsFit g fn hg
  have hcode : (Image.ofProgram final).text.length ≤ obj.text.length := by rw [hpad]; simp
  have hlen : ((Image.ofProgram final).text ++ pad).length ≤ 2 ^ 64 := by
    rw [← hpad]; exact Nat.le_trans (Nat.le_of_lt boots.2) (Nat.le_of_lt bootRet.isLt)
  have th := thunks _ _ progOf
  rw [hpad, hrel] at th
  have inner := nativeMachEvConcl_x86_of (dataAddr := model.link.dataAddr) (funs := funs) (code := (Image.ofProgram final).text)
    (relocs := (Image.ofProgram final).relocs) (qtext := obj.text)
    (instX86_instanceOf (instX86Layout_of_finish hfin hv hfun xretNotEntry xretNe frameFits bifKeys))
    rfl rfl progOf litSees boots (codeQuietX86_of marks.quiet marks.envEndScope marks.landing.outside (by rw [hpad]; exact hlen)) hcode D P F (ThunkReturnX86.of_prefix hextra hlen th)
    leaSym (returnLandingX86_shorter (returnLandingX86_of marks.landing rfl) hcode)
    noSite exports limit16 ahead heapAhead
  rw [hpad] at inner
  have outer := PrefixX86.nativeMachEvConcl_prefix (dataAddr := model.link.dataAddr) (relocs := (Image.ofProgram final).relocs)
    hextra inner
  rw [← hpad, ← hrel] at outer
  exact outer

end BeamcProofs.Top.General
