import BeamcProofs.Top.NativeAssembleX86
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Top.NativeDepthPinnedX86
import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Sim.F0.CertBridgeFits
import BeamcProofs.Top.NativeFrameJumpX86
import BeamcProofs.Top.NativeRedsInstX86
import BeamcProofs.Top.NativeRedsAtInstX86
import BeamcProofs.Top.RegLtStrict
import BeamcProofs.Top.NativeLeaSymInstX86
import BeamcProofs.Top.NativeStubsInstX86
import BeamcProofs.Top.NativeXRetFactsX86
import BeamcProofs.Top.NativeFrameFits
import BeamcProofs.Top.NativeGrowZoneInstX86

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
  -- named: the engine's inputs at the instance
  -- `x86OpFacts_instX86`'s inputs not given by the strict check (`hreg` / `hfreg` / `hpreg` / `hmask` / `hfr`
  -- are, `CertBridgeFits`)
  plain : ∀ f ops (m m' : MState),
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.funcs[f]? = some ops →
      MachStep ops m m' →
      (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
      obj.redsSites (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f m.pc) = none →
      X86PlainBody out.text.val out.relocs.val obj.redsSites
        (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f m.pc)
        (localEnd (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f) m.pc)
  sitePlain : ∀ f k op, (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some op →
      NonLocalOp op → (∀ s n, op ≠ .CallRt s n) →
      (∀ fr, op ≠ .GrowStack fr) → (∀ g n, op = .CallFunc g n → reservedThunk g.val = none) →
      X86PlainZone out.text.val out.relocs.val obj.redsSites
        (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k)
        (localEnd (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f) k)
  movesEnc : MovesEnc (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog)
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
  -- named: the plain zone at a non-literal `LeaSym` (LV's `leaSymXZone`, read by B3's `leaSym_instX86`)
  leaZone : ∀ f k d x,
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog.opAt f k = some (.LeaSym d x) →
      (∀ n, x ≠ .Literal n) →
      obj.redsSites (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k) = none →
      X86PlainZone out.text.val out.relocs.val obj.redsSites
        (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f k)
        (localEnd (opAddrOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog f) k)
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
  obtain ⟨out, w, sites, steps, rets, hv, -, htext, hrelocs, hfun, hsyms, hreds, -, -, hsmaps, hatoms, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  have owedAt := owed final out w sites steps rets rfl hfun hv
  obtain ⟨dep, D⟩ := frameDepth_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog) rfl
  have P := pinnedSafe_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog) rfl
  have o := owedAt dep D
  have etext : (Image.ofProgram final).text = out.text.val := by
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, htext]
  have erelocs : (Image.ofProgram final).relocs = out.relocs.val := by
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hrelocs]
  -- the object's reduction-check sites are the validator's (`DriverAgrees`, `finish_checked`)
  have hsites : obj.redsSites = Sim.VerifyRedsSites.siteCost sites := by
    have ag := agrees
    obtain ⟨-, -, -, -, -, -, -, -, -, hrs⟩ := ag
    rw [hrs]; funext p
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hreds, Sim.VerifyRedsSites.siteCost]
  -- no site at the boot landing: a site has bytes inside the text, the landing is past it
  have noSite : obj.redsSites bootRet.toNat = none := by
    rw [hsites]
    cases hc : Sim.VerifyRedsSites.siteCost sites bootRet.toNat with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨_imm, bs, hat, _hpos, _hcimm, hdec⟩ := Sim.VerifyRedsSites.site_debit ht hv hc
      have h1 := hat.end_le
      have h2 := PrefixX86.decode_nonempty hdec
      have ag := agrees
      obtain ⟨⟨pad, hpad⟩, -⟩ := ag
      have h3 := boots.2
      have h4 : obj.text.length = out.text.val.length + pad.length := by
        rw [hpad, List.length_append, etext]
      omega
  have hl := certified_layout_same _ _ _ _ hv
  have hdj := EncodeVerify.Rows.funcs_disjoint_of_layout _ _ _ _ hl
  have hxr := XRetFactsX86.xret_facts hl st.mach.functions.val.length
  -- no x-entry stub byte in a function's range (V1b's `xentryOutsideFuncs_of_layout`)
  have hXO : StubsInstX86.XEntryOutsideFuncs st.mach out := by
    intro fi f cf b fx hf hcf hx hb x h1 h2 j hj
    have hfi : fi.val < out.funcs.val.length := (List.getElem?_eq_some_iff.mp hcf).1
    have hcfv : out.funcs.val[fi.val] = cf := (List.getElem?_eq_some_iff.mp hcf).2
    have hO := EncodeVerify.Rows.xentryOutsideFuncs_of_layout st.mach out w _ ht hl
    subst hcfv
    exact (hO fi hfi f b fx hx hf hb).2 x h1 h2 j hj
  have hcT := costsThunk_instX86 (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hfreg_of_strict hstrict)
    (Sim.F0.CertBridge.hpreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hmask_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hfr_of_strict hstrict)
  have hrA := RedsAtInstX86.redsAt_instX86 (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) hdj.1 hdj.2
  have F0 := x86OpFacts_instX86 (st := st) (img := Image.ofProgram final)
    (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj)
    (costs := obj.redsSites) (mabi := Sim.F0.AbiWitness.abiReal) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hfreg_of_strict hstrict) (Sim.F0.CertBridge.hpreg_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hmask_of_strict hstrict rfl) (Sim.F0.CertBridge.hfr_of_strict hstrict)
    o.plain
    (by rw [hsites]; exact hrA) o.sitePlain (by rw [hsites]; exact costsRt_instX86 ht hv)
    (by rw [hsites]; exact hcT)
    (by rw [hsites]; exact growZone_instX86 ht hv hdj.2) (by rw [hsites]; exact trapNoSite_certified ht hv) o.movesEnc
    (movesJump_instX86 hstrict ht hv o.movesEnc) (frame_instX86 hstrict)
    (regLt_of_compileSpec cs certified_certifiedMode rfl rfl) (by rw [hsites]; exact StubsInstX86.funcEntry_instX86 ht hv paramsFit hXO)
    (by rw [hsites]; exact StubsInstX86.xretStub_instX86 ht hv)
  -- the image text is a prefix of the object's: quiet there too
  have quietI : CodeQuietX86 out.text.val model.abi := by
    have ag := agrees
    obtain ⟨⟨pad, hpad⟩, -⟩ := ag
    intro s hs
    refine (codeQuietX86_of marks.quiet) s ?_
    rw [hpad, List.length_append, etext]; omega
  have hLea := LeaSymInstX86.leaSym_instX86 (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) (abi := model.abi) (runtime := model.runtime)
    (redsB := x86RedsBackend out.text.val) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hfreg_of_strict hstrict)
    (Sim.F0.CertBridge.hpreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hmask_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hfr_of_strict hstrict) (Sim.F0.CertBridge.hleaSym_of_strict hstrict rfl)
    (Sim.F0.CertBridge.noLiteralLea_of_strict hstrict) quietI (fun _ => rfl) P D
    (by rw [← hsites]; exact o.leaZone)
  have F : X86OpFacts (Image.ofProgram final).text (Image.ofProgram final).relocs obj.redsSites
      Sim.F0.AbiWitness.abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog
      bootRet.toNat (fun f => (fnMask st.mach f).val) reservedThunk
      OpFactsX86Cert.x86CalleeSym (X86EnvOk st.mach out w)
      (x86SymLitName st.mach) (x86XSymAddr out) := by
    rw [etext, erelocs]; exact F0
  exact nativeMachEvConcl_x86_certified (funs := funs) hfin hv hfun boots marks thunks ht hsmaps
    hatoms hsyms agrees EncodeVerify.Rows.encodedRowsSound
    (fun g f hf k hk sp hop => EncodeVerify.Rows.walked st.mach out w sites steps rets hl g f hf k hk sp hop)
    hxr.1 hxr.2
    (FrameFits.frameFits_of_compileSpec (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)).prog)
      cs certified_certifiedMode (fun _ => rfl) (fun _ => rfl)) D P F (by rw [etext, erelocs, hsites]; exact hLea)
    noSite paramsFit o.limit16 o.ahead

end BeamcProofs.Top.General
