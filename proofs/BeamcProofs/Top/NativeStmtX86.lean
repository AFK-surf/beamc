import BeamcProofs.Top.NativeAssembleX86
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Top.NativeDepthPinnedX86

/-!
# `Stmt.nativeMachEv`, x86-64 half, from a certified run (owner K2)

`nativeMachEv_x86_of_owed`: the x86-64 conjunct of `Stmt.nativeMachEv` for every `CertifiedRun`,
given what is still owed at the validated encoding the run's `finish_checked` read (`X86Owed`).
Every field of `X86Owed` is a named input of `nativeMachEvConcl_x86_certified` with its owner
there; the run, the object agreement, the boot, the marks and THUNK-RETURN are the statement's
own premises. As the owed fields are discharged they leave `X86Owed`; when it is empty this is
the conjunct.
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top

/-- **What the x86-64 conjunct still owes** at a certified run's validated encoding `out` / `w`
(step addresses `steps`, safepoint returns `rets`) and finished program `final`. -/
structure X86Owed (World : Type) (obj : Image)
    (model : NativeModel (x86LTSR obj.text obj.relocs).St World) (st : Stages)
    (final out : encode.CompiledProgram) (w : encode.EncodeWitness)
    (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool)))
    (bootRet : BitVec 64)
    (literals : Mem) (dep : Nat → Nat → Bool) (mask : Nat → Nat) (envOk : Nat → MachConsts → Prop)
    (symName : mach.SymRef → String) (xsym : mach.SymRef → Nat) : Prop where
  hP : EncodeVerify.EncodedRowsSound
  hW : ProgOfImageX86.WalkedRows st.mach out rets
  -- named: the layout (V1b, Front B)
  xretNotEntry : x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 (x86XRetAddr out)) = none
  xretNe : BitVec.ofNat 64 (x86XRetAddr out) ≠ 0
  frameFits : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.FrameFits
      Arch.x86
  -- named: the engine's inputs at the instance
  F : X86OpFacts (Image.ofProgram final).text (Image.ofProgram final).relocs obj.redsSites Sim.F0.AbiWitness.abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog bootRet.toNat mask
      reservedThunk OpFactsX86Cert.x86CalleeSym envOk symName xsym
  leaSym : ∀ (t : EventState X86St World) (ms : MachEv.State World) d sym, ms.outcome = .running →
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
      ∃ n u, Lane (X86Edge (Image.ofProgram final).text (Image.ofProgram final).relocs model.abi
          model.runtime (x86RedsBackend (Image.ofProgram final).text) obj.redsSites)
          (EventFinal model.abi) n t u ∧
        X86Exit (Image.ofProgram final).text (Image.ofProgram final).relocs model.abi model.runtime
          (x86RedsBackend (Image.ofProgram final).text) obj.redsSites
          Sim.F0.AbiWitness.abiReal
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
          ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World)
          bootRet.toNat dep (fun _ _ => true) ms u
  noSite : obj.redsSites bootRet.toNat = none
  limit16 : ∀ {x : X86St} {args process proc} {lo top : BitVec 64},
      BootEnteredCore Arch.x86 Sim.F0.AbiWitness.abiReal literals (x.r Arch.x86.ctxReg)
        (x.r Arch.x86.heapReg) (x.r Arch.x86.spReg) x.mem args process proc lo top →
      lo.toNat + Sim.F0.AbiWitness.abiReal.stackGuard + 16 ≤
        (ctxWord Sim.F0.AbiWitness.abiReal (bootView (W := World) (x.r Arch.x86.heapReg) x.mem proc
          lo top) .stackLimit).toNat
  ahead : ∀ call process s0 (lowered : FullSsa.Program) point,
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)) st call
        process s0 →
      X86Ahead Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).tbl World)
        model.runtime s0

/-- **The x86-64 conjunct of `Stmt.nativeMachEv` from a certified run**, given `X86Owed` at the
encoding its `finish_checked` validated. -/
theorem nativeMachEv_x86_of_owed {World : Type} {obj : Image}
    {model : NativeModel (x86LTSR obj.text obj.relocs).St World} {prod : Production}
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages}
    {img : Image} {funs : FunSignatures} {bootRet : BitVec 64} {literals : Mem}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img) (agrees : DriverAgrees obj img)
    (boots : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length)
    (marks : model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
      literals obj.text.length bootRet.toNat)
    (thunks : ∀ (prog : Prog) (tbl : AbiTable World), ProgOfImage Arch.x86 obj literals bootRet prog tbl →
      ThunkReturnX86 obj.text obj.relocs model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch
        (objRows Arch.x86 obj))
    (owed : ∀ (final out : encode.CompiledProgram) (w : encode.EncodeWitness) sites steps rets,
      img = Image.ofProgram final → final.funcs = out.funcs →
      encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (sites, steps, rets)) →
      ∃ mask envOk symName xsym, ∀ dep,
        FrameDepth (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog dep →
        X86Owed World obj model st final out w steps rets bootRet literals dep mask envOk symName xsym) :
    NativeMachEvConcl (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model .LinuxX86_64
      st img obj bootRet literals := by
  obtain ⟨eR, extra, e1, cs, -, final, hfin, rfl⟩ := run
  obtain ⟨mc, -, hstrict⟩ := cs.strictChecked certified_certifiedMode
  have paramsFit : ∀ (g : Nat) (fn : mach.PhysMachFunction), st.mach.functions.val[g]? = some fn →
      fn.nparams.val ≤ Arch.x86.cArgs.length := by
    intro g fn hg
    obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hg
    have := Sim.F0.CertBridge.nparams_le_cArgs_of_strict (target := .LinuxX86_64) hstrict hlt
    rw [hfn] at this
    exact this
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, -, -, hfun, hsyms, -, -, -, hsmaps, hatoms, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  obtain ⟨mask, envOk, symName, xsym, owedAt⟩ := owed final out w sites steps rets rfl hfun hv
  obtain ⟨dep, D⟩ := frameDepth_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog) rfl
  have P := pinnedSafe_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog) rfl
  have o := owedAt dep D
  exact nativeMachEvConcl_x86_certified (funs := funs) hfin hv hfun boots marks thunks ht hsmaps
    hatoms hsyms agrees o.hP o.hW o.xretNotEntry o.xretNe o.frameFits D P o.F o.leaSym
    o.noSite paramsFit o.limit16 o.ahead

end BeamcProofs.Top.General
