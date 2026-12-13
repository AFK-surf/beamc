import BeamcProofs.Top.NativeAssembleX86
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Top.NativeDepthPinnedX86
import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Sim.F0.CertBridgeFits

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
    (literals : Mem) (dep : Nat → Nat → Bool) : Prop where
  hP : EncodeVerify.EncodedRowsSound
  hW : ProgOfImageX86.WalkedRows st.mach out rets
  -- named: the layout (V1b, Front B)
  xretNotEntry : x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 (x86XRetAddr out)) = none
  xretNe : BitVec.ofNat 64 (x86XRetAddr out) ≠ 0
  frameFits : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.FrameFits
      Arch.x86
  -- named: the engine's inputs at the instance
  -- `x86OpFacts_instX86`'s inputs not given by the strict check (`hreg` / `hpreg` / `hmask` / `hfr`
  -- are, `CertBridgeFits`)
  hfreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
      st.mach.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
      X86Fpr d.val ∧ X86Fpr s.val
  plain : ∀ f ops (m m' : MState),
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.funcs[f]? = some ops →
      MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      obj.redsSites (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f m.pc) = none →
      X86PlainBody out.text.val out.relocs.val obj.redsSites
        (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f m.pc)
        (localEnd (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f) m.pc)
  redsAt : ∀ f ops k c, (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.funcs[f]? = some ops → opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f (k + 1) ≠ opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k →
      obj.redsSites (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k) = some c →
      ∃ imm l, ops[k]? = some (.AluRI .Sub 14#u8 imm) ∧ ops[k + 1]? = some (.Jcc .Le l) ∧
        (∃ j, LabelAt ops l j) ∧
        (∀ j, LabelAt ops l j → ¬ (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f (k + 1) ≤ opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f j ∧
          opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f j < opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f (k + 1 + 1))) ∧
        opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k < out.text.val.length ∧
        ∀ x : X86St, x.pc = opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k → ∃ taken t, X86Reduction out.text.val x c taken t
  sitePlain : ∀ f k op, (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some op →
      NonLocalOp op → (∀ s n, op ≠ .CallRt s n) →
      (∀ fr, op ≠ .GrowStack fr) → (∀ g n, op = .CallFunc g n → reservedThunk g.val = none) →
      X86PlainZone out.text.val out.relocs.val obj.redsSites
        (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k)
        (localEnd (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f) k)
  costsRt : ∀ f k s n,
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.CallRt s n) →
      obj.redsSites (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k) = none
  costsThunk : ∀ f k g n kk,
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.CallFunc g n) →
      reservedThunk g.val = some kk →
      obj.redsSites (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k) = none
  growZone : ∀ f k fr,
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.GrowStack fr) →
      X86PlainZone out.text.val out.relocs.val obj.redsSites
        (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k)
        (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f (k + 1) - 5) ∧
      obj.redsSites (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f (k + 1) - 5) = none
  trapNoSite : ∀ p, X86BytesAt out.text.val p [15#u8, 11#u8] → obj.redsSites p = none
  movesEnc : MovesEnc (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog)
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
  movesJump : MovesJump (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog)
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
  frame : ∀ f k fr,
      ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.FrameEnter fr) ∨
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.FrameExit fr)) →
      FrameOk (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
        (fun f => (fnMask st.mach f).val) f fr
  regLt : ∀ f k r,
      (∃ n, (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.CallInd r n)) ∨
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.TailJmpInd r) →
      r.val < 16
  funcEntry : ∀ a f, (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.funcAt a = some f →
      XEntryStub out.text.val out.relocs.val obj.redsSites Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog a.toNat f
  xretStub :
      X86BytesAt out.text.val (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.xret.toNat
        xretLoadBytes ∧
      X86BytesAt out.text.val
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.xret.toNat + 4) retBytes ∧
      X86PlainZone out.text.val out.relocs.val obj.redsSites
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.xret.toNat
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.xret.toNat + 5) ∧
      Sim.F0.AbiWitness.abiReal.ctxOff (.xReg 0) = 104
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
      ∀ dep,
        FrameDepth (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog dep →
        X86Owed World obj model st final out w steps rets bootRet literals dep) :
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
  obtain ⟨out, w, sites, steps, rets, hv, -, htext, hrelocs, hfun, hsyms, -, -, -, hsmaps, hatoms, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  have owedAt := owed final out w sites steps rets rfl hfun hv
  obtain ⟨dep, D⟩ := frameDepth_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog) rfl
  have P := pinnedSafe_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog) rfl
  have o := owedAt dep D
  have F0 := x86OpFacts_instX86 (st := st) (img := Image.ofProgram final)
    (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj)
    (costs := obj.redsSites) (mabi := Sim.F0.AbiWitness.abiReal) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) o.hfreg (Sim.F0.CertBridge.hpreg_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hmask_of_strict hstrict rfl) (Sim.F0.CertBridge.hfr_of_strict hstrict)
    o.plain o.redsAt o.sitePlain o.costsRt o.costsThunk o.growZone o.trapNoSite o.movesEnc
    o.movesJump o.frame o.regLt o.funcEntry o.xretStub
  have etext : (Image.ofProgram final).text = out.text.val := by
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, htext]
  have erelocs : (Image.ofProgram final).relocs = out.relocs.val := by
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hrelocs]
  have F : X86OpFacts (Image.ofProgram final).text (Image.ofProgram final).relocs obj.redsSites
      Sim.F0.AbiWitness.abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
      bootRet.toNat (fun f => (fnMask st.mach f).val) reservedThunk
      OpFactsX86Cert.x86CalleeSym (X86EnvOk st.mach out w)
      (x86SymLitName st.mach) (x86XSymAddr out) := by
    rw [etext, erelocs]; exact F0
  exact nativeMachEvConcl_x86_certified (funs := funs) hfin hv hfun boots marks thunks ht hsmaps
    hatoms hsyms agrees o.hP o.hW o.xretNotEntry o.xretNe o.frameFits D P F o.leaSym
    o.noSite paramsFit o.limit16 o.ahead

end BeamcProofs.Top.General
