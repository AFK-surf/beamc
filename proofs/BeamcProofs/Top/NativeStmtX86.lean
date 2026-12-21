import BeamcProofs.Top.NativeAssembleX86
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Top.NativeDepthPinnedX86
import BeamcProofs.Top.NativeOpFactsInstX86
import BeamcProofs.Sim.F0.CertBridgeFits
import BeamcProofs.Top.NativeFrameJumpX86
import BeamcProofs.Top.NativeRedsInstX86
import BeamcProofs.Top.NativeRedsAtInstX86
import BeamcProofs.Top.RegLtStrict
import BeamcProofs.Top.NativeCallFieldX86
import BeamcProofs.Top.NativeAheadInstX86
import BeamcProofs.Top.NativeSitePlainX86
import BeamcProofs.Top.NativePlainInstX86
import BeamcProofs.Top.NativeLeaSymXZoneX86
import BeamcProofs.Top.NativeLeaSymLitZoneX86
import BeamcProofs.Top.LitSeesRun
import BeamcProofs.Top.NativeMovesEncX86
import BeamcProofs.Top.NativeLeaSymInstX86
import BeamcProofs.Top.NativeStubsInstX86
import BeamcProofs.Top.NativeXRetFactsX86
import BeamcProofs.Top.NativeFrameFits
import BeamcProofs.Top.NativeGrowZoneInstX86

/-!
# `Stmt.nativeMachEv`, x86-64 half, from a certified run (owner K2)

`nativeMachEv_x86`: the x86-64 conjunct of `Stmt.nativeMachEv` for every `CertifiedRun`. Every
input of `nativeMachEvConcl_x86_certified` is discharged at the encoding the run's `finish_checked`
validated; the run, the object agreement, the boot, the marks, the runtime's atoms and BIF table
and THUNK-RETURN are the statement's own (program-independent) premises.
-/

namespace BeamcProofs.Top.General

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top

/-- **The x86-64 conjunct of `Stmt.nativeMachEv` from a certified run.** -/
theorem nativeMachEv_x86 {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World} {prod : Production}
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages}
    {img : Image} {funs : FunSignatures} {bootRet : BitVec 64} {literals : Mem}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img) (agrees : DriverAgrees obj img)
    (boots : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length)
    (marks : model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
      literals obj.text.length bootRet.toNat)
    (loads : model.link.names = obj.atoms)
    (bifTable : Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN model.link model.link.names)
    (interned : model.InternedAtomsAgree)
    (thunks : ∀ (prog : Prog) (tbl : AbiTable World), ProgOfImage Arch.x86 obj literals bootRet prog tbl →
      ThunkReturnX86 obj.text obj.relocs model.link.dataAddr model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch
        (objRows Arch.x86 obj))
    (litRun : LitSeesOfRun st model.link.dataAddr literals)
    (arr : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names)) :
    NativeMachEvConcl (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model .LinuxX86_64
      st img obj bootRet literals := by
  obtain ⟨eR, extra, e1, cs, -, final, hfin, rfl, -⟩ := run
  obtain ⟨mc, -, hstrict⟩ := cs.strictChecked certified_certifiedMode
  have paramsFit : ∀ (g : Nat) (fn : mach.PhysMachFunction), st.mach.functions.val[g]? = some fn →
      fn.nparams.val ≤ Arch.x86.cArgs.length := by
    intro g fn hg
    obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hg
    have := Sim.F0.CertBridge.nparams_le_cArgs_of_strict (target := .LinuxX86_64) hstrict hlt
    rw [hfn] at this
    exact this
  have params256 : ∀ (g : Nat) (fn : mach.PhysMachFunction), st.mach.functions.val[g]? = some fn →
      fn.nparams.val ≤ 256 := fun g fn hg => by
    have := paramsFit g fn hg; simp [Arch.x86] at this; omega
  have csrRows : ProgOfImageX86.CsrMaskRows st.mach := by
    intro g f hf
    have hmask : ProgOfImageX86.isCsrMask = Sim.F0.CertBridge.isCsrMask := by
      funext r; unfold ProgOfImageX86.isCsrMask Sim.F0.CertBridge.isCsrMask; rfl
    unfold ProgOfImageX86.CsrMaskRowsAt
    rw [hmask]
    exact Sim.F0.CertBridge.csr_mask_rows_of_strict hstrict g f hf
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, htext, hrelocs, hfun, hsyms, hreds, -, -, hsmaps, hatoms, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  -- LIT-VALUE-FROM-VERIFY (1): what a literal's `LeaSym` loads represents it (`LitSeesRun`)
  have litSees : LitSees st
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog :=
    litSees_instX86 hstrict (lower_program_literals cs.lowered) litRun
  obtain ⟨dep, D⟩ := frameDepth_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog) rfl
  have P := pinnedSafe_of_strict_funcs hstrict
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog) rfl
  have etext : (Image.ofProgram final).text = out.text.val := by
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, htext]
  have erelocs : (Image.ofProgram final).relocs = out.relocs.val := by
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hrelocs]
  -- the object's reduction-check sites are the validator's (`DriverAgrees`, `finish_checked`)
  have hsites : obj.redsSites = Sim.VerifyRedsSites.siteCost sites := by
    have ag := agrees
    obtain ⟨-, -, -, -, -, -, -, -, -, hrs, -⟩ := ag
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
  have hME := MovesEncX86.movesEnc_of_certified
    (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog) ht hv rfl
    (fun g k => instX86_opAddr_enc g k) (Sim.F0.CertBridge.hmask_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hfr_of_strict hstrict)
  have hPl := PlainX86.plain_instX86 (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := model.link.dataAddr) ht hv
    (Sim.F0.CertBridge.hmask_of_strict hstrict rfl) (Sim.F0.CertBridge.hfr_of_strict hstrict) hdj.2
  have hSP := SitePlainX86.sitePlain_instX86 (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := model.link.dataAddr) ht hv
    (Sim.F0.CertBridge.hmask_of_strict hstrict rfl) (Sim.F0.CertBridge.hfr_of_strict hstrict) hdj.2
    (CallFieldX86.callField_of_certified ht hv rfl (fun g k => instX86_opAddr_enc g k))
  have hcT := costsThunk_instX86 (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := model.link.dataAddr) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hfreg_of_strict hstrict)
    (Sim.F0.CertBridge.hpreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hmask_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hfr_of_strict hstrict)
  have hrA := RedsAtInstX86.redsAt_instX86 (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := model.link.dataAddr) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) hdj.1 hdj.2
  have F0 := x86OpFacts_instX86 (st := st) (img := Image.ofProgram final)
    (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := model.link.dataAddr)
    (costs := obj.redsSites) (mabi := Sim.F0.AbiWitness.abiReal) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hfreg_of_strict hstrict) (Sim.F0.CertBridge.hpreg_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hmask_of_strict hstrict rfl) (Sim.F0.CertBridge.hfr_of_strict hstrict)
    (by rw [hsites]; exact hPl)
    (by rw [hsites]; exact hrA) (by rw [hsites]; exact hSP) (by rw [hsites]; exact costsRt_instX86 ht hv)
    (by rw [hsites]; exact hcT)
    (by rw [hsites]; exact growZone_instX86 ht hv hdj.2) (by rw [hsites]; exact trapNoSite_certified ht hv) hME
    (movesJump_instX86 hstrict ht hv hME) (frame_instX86 hstrict)
    (regLt_of_compileSpec cs certified_certifiedMode rfl rfl) (by rw [hsites]; exact StubsInstX86.funcEntry_instX86 ht hv params256 hXO)
    (by rw [hsites]; exact StubsInstX86.xretStub_instX86 ht hv)
  -- the image text is a prefix of the object's: quiet there too
  have quietI : CodeQuietX86 out.text.val model.abi := by
    have ag := agrees
    obtain ⟨⟨pad, hpad⟩, -⟩ := ag
    intro s hs
    refine (codeQuietX86_of marks.quiet marks.envEndScope
      (Nat.le_trans (Nat.le_of_lt boots.2) (Nat.le_of_lt bootRet.isLt))) s ?_
    rw [hpad, List.length_append, etext]; omega
  have hLea := LeaSymInstX86.leaSym_instX86 (dataAddr := model.link.dataAddr) (img := Image.ofProgram final) (bootRet := bootRet)
    (literals := literals) (bifOfKey := directBifKey obj) (abi := model.abi) (runtime := model.runtime)
    (redsB := x86RedsBackend out.text.val) ht hv
    (Sim.F0.CertBridge.hreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hfreg_of_strict hstrict)
    (Sim.F0.CertBridge.hpreg_of_strict hstrict rfl) (Sim.F0.CertBridge.hmask_of_strict hstrict rfl)
    (Sim.F0.CertBridge.hfr_of_strict hstrict) (Sim.F0.CertBridge.hleaSym_of_strict hstrict rfl)
    (hlinked_of_run hstrict (lower_program_literals cs.lowered) litRun)
    quietI (fun _ => rfl) P D
    (LeaSymXZoneX86.leaSymXZone_instX86 ht hv hdj.2)
    (LeaSymLitZoneX86.litZone_instX86 ht hv hdj.2)
  have F : X86OpFacts (Image.ofProgram final).text (Image.ofProgram final).relocs obj.redsSites
      Sim.F0.AbiWitness.abiReal
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
      bootRet.toNat (fun f => (fnMask st.mach f).val) reservedThunk
      OpFactsX86Cert.x86CalleeSym (X86EnvOk st.mach out w)
      (x86SymLitName st.mach) (x86XSymAddr out) := by
    rw [etext, erelocs]; exact F0
  exact nativeMachEvConcl_x86_certified (funs := funs) hfin hv hfun boots marks thunks ht hsmaps
    hatoms hsyms agrees EncodeVerify.Rows.encodedRowsSound
    (fun g f hf k hk sp hop => EncodeVerify.Rows.walked st.mach out w sites steps rets hl g f hf k hk sp hop)
    hxr.1 hxr.2
    (FrameFits.frameFits_of_compileSpec (P := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog)
      cs certified_certifiedMode (fun _ => rfl) (fun _ => rfl)) D P F (by rw [etext, erelocs, hsites]; exact hLea)
    noSite paramsFit csrRows (fun e => e.limitLo) arr
    (ahead_instX86 cs hv agrees hatoms loads bifTable interned litSees arr) litSees

/-- **The x86-64 conjunct of `Stmt.nativeMachEv`**, exactly as the statement writes it. -/
theorem stmt_nativeMachEv_x86 :
    ∀ (World : Type) (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : Mem),
    CertifiedRun prod raw .LinuxX86_64 witness st img → DriverAgrees obj img → model.Coherent →
    model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEntered.BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length →
    model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
      literals obj.text.length bootRet.toNat →
    -- the runtime's atoms are the object's (`LoadsImage.loads`, META-LOAD) and its BIF table agrees
    -- with the compiler's BIF-first reading on them (`R-RT-BIFTABLE`, `LoadsImage.bifTable`)
    model.link.names = obj.atoms →
    Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN model.link model.link.names →
    model.InternedAtomsAgree →
    -- THUNK-RETURN (META-RT): for every program the object describes (`ProgOfImage`)
    (∀ (prog : Prog) (tbl : AbiTable World), ProgOfImage Arch.x86 obj literals bootRet prog tbl →
      ThunkReturnX86 obj.text obj.relocs model.link.dataAddr model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch (objRows Arch.x86 obj)) →
    LitSeesOfRun st model.link.dataAddr literals →
    -- SIGNAL-FETCH-COMMUTE, message half (named premise): the admitted BIFs commute with early
    -- fetches (`FETCH-LOCAL`, per admitted row). Messages and exits may arrive; a fetched exit
    -- ends the process inside the call (the per-row exit clause; `NO-EXIT-SIGNAL` lifted, #1947).
    model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names) →
    NativeMachEvConcl (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model .LinuxX86_64
      st img obj bootRet literals := by
  intro World obj model prod raw witness st img funs bootRet literals run agrees _coherent boots marks
    loads bifTable interned thunks litRun arr
  exact nativeMachEv_x86 run agrees boots marks loads bifTable interned thunks litRun arr

/-- **`Stmt.nativeMachEv`** (x86-64). -/
theorem nativeMachEv_all : Stmt.nativeMachEv := stmt_nativeMachEv_x86

end BeamcProofs.Top.General
