import BeamcProofs.RouteB.Checker.MakeFunPreRun
import BeamcProofs.RouteB.Checker.RtOutMakeFun
import BeamcProofs.RouteB.E2.MakeFunRegs
import BeamcProofs.Top.CutProg
import BeamcProofs.Top.MakeFunSourceOfImage

/-!
# `MakeFunOk` and `MakeFunLinked` of a certified run's CUT program (MAKEFUN-CALL-RUN, GUARD-PRE; LV)

`makeFunOk_wprog`: the premise `RtOutMakeFun.out_makeFun` takes, at the whole program of the accepted data
(`CutProg.wprog`): `MakeFunSourceOfImage.makeFun_compiled` at every `CallRt MakeFun` the producer accepted. Its premises
beside the accepted data are those of `makeFun_compiled`: the run's end, the driver and the linked image.

`makeFunLinked_wprog`: the premise `MakeFunPreRun.rtPre_makeFun` takes, there too: the same call's argument registers
(`MakeFunRegs.makeFun_regs`) and the image's rows for its function (`MakeFunSource.link`).

The proofs do not use it, but no certified image has a `MakeFun` call yet, so until the symbol is admitted there is no
call for this to speak of. The change that admits it reads this at the run.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutMakeFun

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MakeFunPreRun (MakeFunLinked)
open BeamcProofs.RouteB.Checker.RtOutMakeFun (MakeFunOk)
open BeamcProofs.RouteB.E2 (SigsOf entry_params_verified makeFun_regs)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg
open BeamcProofs.Top.LiftFunIndex (funIndexOf_some)
open BeamcProofs.Top.MakeFunSourceOfImage (makeFun_compiled)

variable {World : Type}

/-- The capture counts of a run's FunT table are 32-bit numbers. -/
theorem funIndex_lt {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (spec : CompileSpec bm raw target witness extra st)
    {mod id k n : Nat} (key : st.funIndex mod id = some (k, n)) : n < 2 ^ 32 := by
  obtain ⟨plan, prepared, -, -, -⟩ := BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables spec.lifted
  rw [Stages.funIndex_of_prepared prepared] at key
  obtain ⟨_, _, _, -, -, -, fe, -, _, -, -, -, hn⟩ := funIndexOf_some key
  rw [← hn]
  exact fe.num_free.hBounds

/-- **The image's closures are the source's, at a certified run's CUT program.** Without an instance until `MakeFun` is
admitted: a finished encoding has no such call (`CutRtOps.rt_op_of_layout`). -/
theorem makeFunOk_wprog {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    {extra : Slice BeamcCore.Opt.ssa.FuncId} {st : Stages} {bm : Std.U64} [CertMode bm]
    (spec : CompileSpec bm raw .LinuxX86_64 witness extra st)
    {Ends : Type} {ends : BeamcCore.Orch.PipelineEnds Ends} {eR e1 : Ends}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out) {obj : Image} (driver : DriverAgrees obj (Image.ofProgram out))
    {E : CutEnv World} (arch : E.arch = Arch.x86) {literals : ConstArea} {bootRet : BitVec 64}
    (image : ProgOfImage E.arch obj literals bootRet E.prog E.tbl) (lambdas : literals.lambda = obj.lambdaCode)
    (syms : ∀ g, g < st.mach.functions.val.length → ∀ (cg : Std.U32) (cf : BeamcCore.Verify.encode.CompiledFunc),
      out.funcs.val[cg.val]? = some cf → (E.prog.consts g).syms (.XEntry cg) = BitVec.ofNat 64 cf.xentry.val)
    {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)} {D : Nat → CutFnData}
    {W : Nat → SegCalls} (src : SigsOf st.low.functions.val sigs.val)
    (A : ProgData st.low st.mach certs sigs E (lowOf st) (some st.funIndex) D W) {rd : RunData} {mabi : Abi} :
    MakeFunOk (wprog E (lowOf st) (some st.funIndex) st.mach.functions.val.length D W rd) mabi := by
  intro g hg ci m cl hC n0 o hop hr
  have hg : g < st.mach.functions.val.length := hg
  have hC : (W g).C ci m = some cl := hC
  have calls := A.calls g hg
  have ci_lt := A.dom g hg ci m cl hC
  have hpf : st.mach.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  have e := cl.eq
  rw [hr, hop] at e
  have ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok ri ∧
      mach_verify.segprod.regs_of ri = ok cl.pB.ri := by
    rw [((calls.inv ci ci_lt).lp _ _ hC).2.ri]
    exact calls.ri
  have hsrc : SigsOf st.low.functions.val (W g).sigs.val := by
    rw [A.sigs g hg]
    exact src
  obtain ⟨f, n, j, k, lf, hj, str, ⟨words, ar1, hx, ws, roots, imm, himm, ho⟩, -, ms, main⟩ :=
    makeFun_compiled (abi := mabi) (runtime := E.runtime) spec hfin linked driver image lambdas (syms g hg) hpf
      (cl.atOp.trans (congrArg some hop)) e ri (by rw [arch]; rfl) hsrc
  have hn : (UScalar.cast .U32 n).val = n.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (funIndex_lt spec ms.key)
  have hf : lf.ssa.id = f := UScalar.eq_of_val_eq ms.func
  refine ⟨f, UScalar.cast .U32 n, .local lf.ssa.mod_atom.val k (lf.ssa.param_types.val.length - n.val),
    ⟨words, ar1, ws, roots, imm, hx, himm, ho⟩, fun d free hfree => ?_, j, hj, str,
    fun ms' s s' tr w₁ run hs henv hold => ?_⟩
  · rw [← hf]
    exact (main _ _ _ d free (hfree.trans hn)).1
  · -- any list of that many values will do: the barrier's operands
    have hw : words.val.length = n.val := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx).1.trans hn
    obtain ⟨h1, h2, caps, -, h3, h4⟩ := (main (D g).lf.ssa 0 [] f words hw).2 ms' s s' tr w₁ run hs henv hold
    rw [hn]
    exact ⟨h1, h2, caps, h3, h4⟩

/-- **The image has the closures the producer accepted, at a certified run's CUT program.** Without an instance until
`MakeFun` is admitted, like `makeFunOk_wprog`. -/
theorem makeFunLinked_wprog {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    {extra : Slice BeamcCore.Opt.ssa.FuncId} {st : Stages} {bm : Std.U64} [CertMode bm]
    (spec : CompileSpec bm raw .LinuxX86_64 witness extra st)
    {Ends : Type} {ends : BeamcCore.Orch.PipelineEnds Ends} {eR e1 : Ends}
    {out : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out, e1))
    (linked : LinkedRowsChecked st.beam st.mach out) {obj : Image} (driver : DriverAgrees obj (Image.ofProgram out))
    {E : CutEnv World} (arch : E.arch = Arch.x86) {literals : ConstArea} {bootRet : BitVec 64}
    (image : ProgOfImage E.arch obj literals bootRet E.prog E.tbl) (lambdas : literals.lambda = obj.lambdaCode)
    (syms : ∀ g, g < st.mach.functions.val.length → ∀ (cg : Std.U32) (cf : BeamcCore.Verify.encode.CompiledFunc),
      out.funcs.val[cg.val]? = some cf → (E.prog.consts g).syms (.XEntry cg) = BitVec.ofNat 64 cf.xentry.val)
    {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)} {D : Nat → CutFnData}
    {W : Nat → SegCalls} (src : SigsOf st.low.functions.val sigs.val)
    (A : ProgData st.low st.mach certs sigs E (lowOf st) (some st.funIndex) D W) {rd : RunData} :
    MakeFunLinked (wprog E (lowOf st) (some st.funIndex) st.mach.functions.val.length D W rd) := by
  intro g hg ci m cl hC n0 o hop hr
  have hg : g < st.mach.functions.val.length := hg
  have hC : (W g).C ci m = some cl := hC
  have calls := A.calls g hg
  have ci_lt := A.dom g hg ci m cl hC
  have hpf : st.mach.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  have e := cl.eq
  rw [hr, hop] at e
  have ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok ri ∧
      mach_verify.segprod.regs_of ri = ok cl.pB.ri := by
    rw [((calls.inv ci ci_lt).lp _ _ hC).2.ri]
    exact calls.ri
  have hsrc : SigsOf st.low.functions.val (W g).sigs.val := by
    rw [A.sigs g hg]
    exact src
  have cargs : E.arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs .LinuxX86_64 := by rw [arch]; rfl
  obtain ⟨f, n, -, k, lf, -, -, ⟨words, ar1, hx, ws, roots, imm, himm, ho⟩, hlf, ms, -⟩ :=
    makeFun_compiled (abi := BeamcProofs.Sim.F0.AbiWitness.abiReal) (runtime := E.runtime) spec hfin linked driver image
      lambdas (syms g hg) hpf (cl.atOp.trans (congrArg some hop)) e ri cargs hsrc
  obtain ⟨f', n', np, fv, j, hj, str, hsig, h16, ⟨words', ar1', hx', ws', roots', imm', himm', ho'⟩, regs⟩ :=
    makeFun_regs (arch := E.arch) e ri cargs
  -- both read the call's one barrier
  have eo := ho.symm.trans ho'
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at eo
  obtain ⟨⟨-, rfl, rfl, -⟩, -⟩ := eo
  have ef : f = f' := by
    have h := himm.symm.trans himm'
    simp only [List.cons.injEq, and_true] at h
    exact BeamcProofs.RouteB.Checker.RtOutRun.cast64_inj h
  subst ef
  have hn : (UScalar.cast .U32 n).val = n.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (funIndex_lt spec ms.key)
  have hn' : (UScalar.cast .U32 n').val = n'.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have en : n'.val = n.val := by
    have l := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx).1
    have l' := (BeamcProofs.CertCheck.SegprodSound.xreg_words_writes hx').1
    omega
  -- the checker's parameter count is the source function's
  have harity : np.val = lf.ssa.param_types.val.length := by
    obtain ⟨lf', m', hlf', hm, hmv⟩ := hsrc _ _ _ hsig
    rw [hlf] at hlf'
    cases hlf'
    rw [← hmv]
    exact entry_params_verified
      (CutEntryTerms.recheck_code (spec.rechecked (CertMode.certified (mode := bm))) f.val lf hlf) hm
  refine ⟨UScalar.cast .U32 n, ⟨words, ar1, ws, roots, imm, hx, ho⟩, j, hj, str, fun st' run henv => ?_⟩
  obtain ⟨r1, r2, r3⟩ := regs st' run
  have henv : (st' cl.pos.val).env = E.prog.consts g := henv
  rw [henv] at r1
  refine ⟨f.val, k, ?_, ms.link.funIndex, ?_, ?_, ?_⟩
  · show E.prog.funcAt (E.arch.arg _ 1) = _
    rw [r1]
    exact ms.link.xentry f rfl
  · show (E.arch.arg _ 3).toNat = _
    rw [r3, en, hn]
  · show (E.arch.arg _ 2).toNat < _
    rw [r2]
    exact lt_of_le_of_lt (Nat.sub_le _ _) np.hBounds
  · show E.prog.literals.lambda (E.prog.modAtom f.val) k (E.arch.arg _ 2).toNat _ =
      some (wordU (E.arch.arg _ 1))
    rw [r1, r2, ms.link.modAtom, hn, en, harity]
    exact ms.link.lambda f rfl

end BeamcProofs.Top.CutMakeFun
