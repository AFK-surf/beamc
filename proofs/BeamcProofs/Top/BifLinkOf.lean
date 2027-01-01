import BeamcProofs.RouteB.Checker.RtOutRun
import BeamcProofs.RouteB.Checker.RtOutSend
import BeamcProofs.Top.CutCallers
import BeamcProofs.Top.CutInst

/-!
# `BifLink` of an accepted program (WHOLE-STEP; V1b)

`RtOutRun.BifLink` is what a call of an admitted builtin asks of the linked program and of the runtime. Here it is
given for the whole program `CutProg.wprog` of an accepted `check_program_cut` on x86-64:

* `bifLink_of`, over any environment: `code` and `res`, the propagation code after a direct builtin's and a packed
  resolver's call, from `CutPropCode` (P4), their lengths being among the run's (`CutCallers.UlensOk`); the other
  fields are premises;
* `sendCode_of`, over any environment: `RtOutSend.SendCode`, the check after each `send`, from `CutPropCode.send_code`;
* `bifLink_inst`, at the instance `instX86` of a finished encoding: `atoms`, `exports`, `notApply` and `xret0` are
  proved from the run and the loader's premises below.

Premises of `bifLink_inst` on the runtime and the loader, not proved of any compiled program: `loads`, `bifTable`
(R-RT-BIFTABLE) and `interned`, all fields of `NativeModel.LoadsImage`; and `apart`
(R-RT-FETCH-APART, TCB-ORACLE), which no field of `LoadsImage` gives: the CUT statement takes it (`FetchApartAtBoot`),
at the pid of the boot's process, which `PidRun.run_pid` keeps along the run.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.BifLinkOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.OwnCheck (not_localCheck_of_checkAt)
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink BifSync)
open BeamcProofs.RouteB.Checker.RtOutSend (SendCode)
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (OtpBifTableN)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top
open BeamcProofs.Top.CutCallers (UlensOk)
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutInst (instEnv linkedX86_inst)
open BeamcProofs.Top.CutProg
open BeamcProofs.Top.CutPropCode (bif_code resolver_code send_code)
open BeamcProofs.Top.General

variable {World : Type}

/-- **`BifLink` of an accepted program** on x86-64, over any environment. -/
theorem bifLink_of {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World}
    {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}
    (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs = ok (k, opt_verify.VALID))
    (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) (U : UlensOk E.prog rd.ulens)
    {names : List String} {pid : EntityId} (atoms : ∀ n, E.prog.atomName n = names.getD n "")
    (exports : ∀ m f a, F0Builtin (E.prog.atomName m) (E.prog.atomName f) a → E.code.exports m f a = .builtin)
    (notApply : BeamcProofs.Sim.F0.F0ApplyFree E.runtime E.prog)
    (apart : E.runtime.F0FetchApart pid names) (xret0 : E.prog.xret ≠ 0) :
    BifLink (wprog E p t mach'.functions.val.length D W rd) names pid where
  atoms := atoms
  exports := exports
  notApply := notApply
  apart := apart
  code g pc f n hop hf own := by
    obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ := bif_code rd h L A hop hf own
    exact ⟨ops, pcs, U g ops _ h2 h3.1 (by omega), h2, h3, h4, h5, h6⟩
  res g pc f n hop hf := by
    obtain ⟨-, ops, pcs, h1, h2, h3, h4, h5, h6⟩ := resolver_code rd h L A hop hf
    exact ⟨ops, pcs, U g ops _ h2 h3.1 (by omega), h2, h3, h4, h5, h6⟩
  xret0 := xret0

/-- **`SendCode` of an accepted program** on x86-64, over any environment: the producer folds the check after a `send`. -/
theorem sendCode_of {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World}
    {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}
    (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs = ok (k, opt_verify.VALID))
    (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) (U : UlensOk E.prog rd.ulens) :
    SendCode (wprog E p t mach'.functions.val.length D W rd) := by
  intro g pc n hop
  obtain ⟨⟨q, l, rfl, K⟩, ops, pcs, h1, h2, h3, h4, r, imm, h5, hv⟩ := send_code (rd := rd) h L A hop
  refine ⟨not_localCheck_of_checkAt (P := wprog E p t mach'.functions.val.length D W rd) K, ops, pcs,
    U g ops _ h2 h3.1 (by omega), h2, h3, h4, fun l' e => ?_, fun a i e => ?_⟩
  · cases h5.symm.trans e
  · cases h5.symm.trans e
    exact hv

/-- **`BifLink` at a finished encoding of a certified run**, under the loader's names. -/
theorem bifLink_inst {mode : U64} {raw : List (Slice Std.U8)} {wit : BeamcCore.Opt.witness.ProgramWitness}
    {extra : Slice BeamcCore.Opt.ssa.FuncId} {st : Stages}
    (cs : CompileSpec mode raw .LinuxX86_64 wit extra st) (cert : certified mode = true)
    {obj : Image} {bootRet : BitVec 64} {literals : ConstArea} {addrOf : String → Option (BitVec 64)}
    {final out : BeamcCore.Verify.encode.CompiledProgram} {w : BeamcCore.Verify.encode.EncodeWitness}
    {sites steps rets} (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    {link : BeamcProofs.Frontend.Linkage} {lowered : FullSsa.Program}
    {ft : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) ft = some lowered)
    {runtime : Runtime World} (loads : link.names = obj.atoms) (bifTable : OtpBifTableN link link.names)
    (interned : RuntimeAtomsAgree link.names runtime)
    {pid : EntityId} (apart : runtime.F0FetchApart pid link.names)
    {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)}
    {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}
    (h : certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64 st.mach certs = ok (k, opt_verify.VALID))
    (A : ProgData st.low st.mach certs sigs
      (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
        runtime lowered st addrOf) p t D W)
    (U : UlensOk (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog
      rd.ulens) :
    BifLink (wprog (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
      runtime lowered st addrOf) p t st.mach.functions.val.length D W rd) link.names pid := by
  have inst := instX86_vals (st := st) (img := Image.ofProgram final) (out := out) (w := w) (addrs := steps)
    (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := addrOf)
    (by funext k; unfold directBifKey; rw [atomsOf_layout enc.layout enc.agrees enc.atoms rfl])
  -- the loader's names are the selected program's, so the lowered program's
  have names := atomsOf_layout enc.layout enc.agrees enc.atoms loads
  have eqs := atomsEq_of_compileSpec cs cert
  have lowNames : (alloc.vec.Vec.deref (lowOf st).atom_table).val = link.names := by
    have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e0, names]
    exact (eqs.1.trans eqs.2.1).symm
  have atomName : ∀ n, (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
      addrOf).prog.atomName n = link.names.getD n "" := fun n => by
    rw [names]
    exact inst.atomName n
  refine bifLink_of h (linkedX86_inst enc runtime lowered) A U atomName ?_ ?_ apart ?_
  · exact hexp_of_compileSpec cs cert (eqs.1.trans eqs.2.1) built (by rw [lowNames]; exact bifTable) inst
  · exact f0ApplyFree_of_names inst ((RuntimeAtomsAgree.names interned).trans names)
  · exact (XRetFactsX86.xret_facts (certified_layout_same _ _ _ _ enc.layout) st.mach.functions.val.length).2

/-- **`BifSync` of an accepted program** on x86-64, over any environment: directly from
`Runtime.Sync` at the boot process's pid with explicit `drainPrefix`. -/
theorem bifSync_of {E : CutEnv World}
    {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {n : Nat} {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}
    {names : List String} {pid : EntityId}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (atoms : ∀ i, E.prog.atomName i = names.getD i "")
    (sync : E.runtime.Sync pid (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a) drainPrefix) :
    BifSync (wprog E p t n D W rd) names pid drainPrefix :=
  ⟨sync⟩

/-- **`BifSync` at a finished encoding of a certified run**, under the loader's names. -/
theorem bifSync_inst {st : Stages} {obj : Image} {bootRet : BitVec 64} {literals : ConstArea}
    {addrOf : String → Option (BitVec 64)} {final out : BeamcCore.Verify.encode.CompiledProgram}
    {w : BeamcCore.Verify.encode.EncodeWitness} {sites steps rets}
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    {link : BeamcProofs.Frontend.Linkage} {lowered : FullSsa.Program}
    {runtime : Runtime World} (loads : link.names = obj.atoms)
    {pid : EntityId} {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (sync : runtime.Sync pid (fun m f a => F0Commutes (link.names.getD m "") (link.names.getD f "") a) drainPrefix)
    {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData} :
    BifSync (wprog (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
      runtime lowered st addrOf) p t st.mach.functions.val.length D W rd) link.names pid drainPrefix := by
  have inst := instX86_vals (st := st) (img := Image.ofProgram final) (out := out) (w := w) (addrs := steps)
    (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := addrOf)
    (by funext k; unfold directBifKey; rw [atomsOf_layout enc.layout enc.agrees enc.atoms rfl])
  have names := atomsOf_layout enc.layout enc.agrees enc.atoms loads
  exact bifSync_of (fun n => by rw [names]; exact inst.atomName n) sync

end BeamcProofs.Top.BifLinkOf
