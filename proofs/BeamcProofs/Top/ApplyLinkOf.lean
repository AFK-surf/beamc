import BeamcProofs.RouteB.Checker.RtOutApplyMfa
import BeamcProofs.Top.CutCallers
import BeamcProofs.Top.CutExportArity
import BeamcProofs.Top.CutInst
import BeamcProofs.Top.CutPropCode
import BeamcProofs.Top.EntryLink
import BeamcProofs.Top.ExportsAgree

/-!
# `ApplyLink` of a certified run's CUT program (TAIL-APPLY-RUN)

`RtOutApplyMfa.ApplyLink` is what a dynamic apply asks of the linked program. By field:

* `code` (`apply_code`): the producer takes a `CallRt ApplyMfa` only as a resolver's call, tail or not, whose check
  against `0` goes to a propagation block;
* `nonzero`, `function` (`function_inst`): an address the resolver finds is the x-entry of the function the export's row
  names (`ExportsAgree.entry_row`), which the lowered program exports under that name (`CutInst.exports_lowOf`), of as
  many parameters as the row's arity (`CutExportArity`), all terms (`CutEntryTerms`);
* `missing` (`missing_inst`): a name with no row is not exported by the lowered program either, so the link answers it:
  a builtin there is a BIF-first name (R-RT-BIFTABLE, `LoadsImage.bifTable`). Of the names that are not BIF first.

`applyLink_inst`: `ApplyLink` at a finished encoding of a certified run.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.ApplyLinkOf

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls TailRes tailRes_mfa)
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink)
open BeamcProofs.RouteB.Checker.ApplyMfaPreRun (applyMfa_cases)
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode Loads)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (foldPcs foldPcs_length propCode_fold)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroPred (prop_block_congr)
open BeamcProofs.RouteB.Checker.MacroWindow (resolver_ops tail_ops)
open BeamcProofs.RouteB.Checker.PropCodeOf
open BeamcProofs.RouteB.Checker.ResolverTgt (resolver_prop tail_prop)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (ApplyLink)
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstExactN BifFirstN not_builtin_of_not_bifFirstN
  programExt_exports_of_none)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top
open BeamcProofs.Top.CutCallers (UlensOk)
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutProg
open BeamcProofs.Top.CutPropCode (codeFacts_of)
open BeamcProofs.Top.ExportsAgree (entry_row exportId_eq_find)
open BeamcProofs.Top.General

variable {World : Type}

/-! ## The code after the call -/

/-- **After a dynamic apply's call**: the check against `0`, then the block that loads the non-value. -/
theorem apply_code {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    {rd : RunData} (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) {ci : Usize} {j : Nat}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call (W g).mf (W g).sigs (W g).atoms} (hC : (W g).C ci j = some c)
    {n : U32} (hop : c.op = .CallRt .ApplyMfa n) :
    ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat), pcs.length ≤ ops.length + 3 ∧
      (wprog E p t mach'.functions.val.length D W rd).prog.funcs[g]? = some ops ∧
      PropCode (wprog E p t mach'.functions.val.length D W rd).arch
        (wprog E p t mach'.functions.val.length D W rd).prog g ops pcs ∧
      pcs[0]? = some (c.pos.val + 1) ∧ Loads ops pcs 0 ∧
      ∃ r imm, ops[c.pos.val + 1]? = some (.CmpRI r imm) ∧ imm.bv.signExtend 64 = 0 := by
  obtain ⟨code, F⟩ := codeFacts_of st L A hg
  have hci := A.dom g hg ci j c hC
  have X := A.calls g hg
  obtain ⟨l, o1, o2, hb⟩ : ∃ l, (W g).mf.ops.val[c.pos.val + 1]? = some (.CmpRI c.pB.ri.cret 0#i32) ∧
      (W g).mf.ops.val[c.pos.val + 2]? = some (.Jcc .Eq l) ∧
      mach_verify.segprod.prop_block c.pB (W g).mf l = ok true := by
    rcases applyMfa_cases hC (X.noErr ci hci) hop with hT | ⟨-, h⟩
    · obtain ⟨l, _, o1, o2, -, -⟩ := tail_ops (tailRes_mfa hT)
      exact ⟨l, o1, o2, tail_prop (tailRes_mfa hT) o2⟩
    · obtain ⟨l, _, o1, o2, -⟩ := resolver_ops h
      exact ⟨l, o1, o2, resolver_prop h o2⟩
  have R := ((X.inv ci hci).lp j c hC).2
  rw [prop_block_congr R] at hb
  rw [R.ri] at o1
  obtain ⟨a, i2, hl, hle, hret, blk, m, d, w, hm1, hm2, hm⟩ := block_of F (F.jump _ l (.inr ⟨_, o2⟩)) hb
  have h2 := (List.getElem?_eq_some_iff.mp hret).1
  have hlen := foldPcs_length (c.pos.val + 1) a i2 hle
  have hi : m - a + 2 < (foldPcs (c.pos.val + 1) a i2).length := by omega
  have e : (foldPcs (c.pos.val + 1) a i2)[m - a + 2]'hi = m := by
    simp only [foldPcs, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    omega
  exact ⟨_, foldPcs (c.pos.val + 1) a i2, by omega, code,
    propCode_fold o1 F.cret (.inr rfl) o2 hl (fun k' h' => F.uniq l _ _ h' hl) hle blk hret, rfl,
    ⟨m - a + 2, hi, Nat.zero_le _, d, w, by rw [e]; exact hm⟩, _, _, o1, rfl⟩

/-! ## The export table -/

section
variable {mode : U64} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness} {extra : Slice ssa.FuncId}
  {st : Stages}

/-- The export rows of the lowered program are the selected one's. -/
theorem exports_low {target : Target} (cs : CompileSpec mode raw target wit extra st) :
    st.low.exports.val = st.mach.exports.val ∧ (lowOf st).exports.val = st.mach.exports.val := by
  have h1 := select_exports cs.selected
  have h2 := lower_exports cs.lowered
  refine ⟨by rw [h1], ?_⟩
  rw [h1, h2]
  rfl

/-- **A lowered function's parameters are terms**, as many as its entry block's. -/
theorem params_low [CertMode mode] {target : Target} (cs : CompileSpec mode raw target wit extra st) {g : Nat}
    {lf : BeamcCore.Mach.lower_rt.LowFunction} (hlf : st.low.functions.val[g]? = some lf) :
    ∃ b0, lf.ssa.blocks.val[0]? = some b0 ∧ lf.ssa.param_types.val.length = b0.params.val.length ∧
      ∀ t ∈ lf.ssa.param_types.val, t = .Term := by
  have cert : certified mode = true := CertMode.certified
  have code := CutEntryTerms.recheck_code (cs.rechecked cert) g lf hlf
  obtain ⟨⟨h0, -, hpar, hpt, -⟩, -⟩ := BeamcProofs.Ssa.verify_struct lf.ssa code
  obtain ⟨_, -, hlen, each⟩ := Sim.SsaToMach.LowerRtProgram.lower_program_functions cs.lowered
  obtain ⟨hg, hgv⟩ := List.getElem?_eq_some_iff.mp hlf
  have hp : g < st.optimized.functions.val.length := by omega
  have same := (Sim.SsaToMach.LowerRtProgram.DomainShape.certified_ids (CertMode.lowerRt (mode := mode))
    (each g hg hp)).2
  rw [hgv] at same
  have hcore : st.core.functions.val[g]? = some st.optimized.functions.val[g] := by
    rw [← optimized_eq_core cs.optimized cert]
    exact List.getElem?_eq_getElem hp
  refine ⟨lf.ssa.blocks.val[0], List.getElem?_eq_getElem h0, by omega, fun t ht => ?_⟩
  rw [same] at ht
  exact CutEntryTerms.lift_param_types cs.lifted g _ hcore t ht

variable {obj : Image} {bootRet : BitVec 64} {literals : ConstArea} {addrOf : String → Option (BitVec 64)}
  {final out : BeamcCore.Verify.encode.CompiledProgram} {w : BeamcCore.Verify.encode.EncodeWitness}
  {sites : alloc.vec.Vec (U32 × U32)} {steps : alloc.vec.Vec (alloc.vec.Vec U32)}
  {rets : alloc.vec.Vec (alloc.vec.Vec (U32 × Bool))} {link : BeamcProofs.Frontend.Linkage}
  {lowered : FullSsa.Program} {ft : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {End : Type} {ends : BeamcCore.Orch.PipelineEnds End} {eR e1 : End}
  {out0 : BeamcCore.Verify.encode.CompiledProgram}

/-- The instance's export table is the run's own output's. -/
theorem exportOf_inst (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (driver : DriverAgrees obj (Image.ofProgram out0)) (m f a : Nat) :
    (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf m f a =
      ((Image.ofProgram out0).entries m f a).map (BitVec.ofNat 64) := by
  obtain ⟨-, -, h1, -⟩ := enc.agrees
  obtain ⟨-, -, h2, -⟩ := driver
  show ((Image.ofProgram final).entries m f a).map (BitVec.ofNat 64) = _
  rw [← h1, h2]

/-- **An address the resolver finds** is not null, and is the x-entry of a function of term parameters that the lowered
program exports under the name. -/
theorem function_inst [CertMode mode] (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (driver : DriverAgrees obj (Image.ofProgram out0)) {runtime : Runtime World}
    (built : programExt (lowOf st) (linkExternal link) ft = some lowered)
    (names : runtime.atomNames = (alloc.vec.Vec.deref (lowOf st).atom_table).val)
    {certs : Slice certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
    (h : certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64 st.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData st.low st.mach certs sigs E p t D W) {m f a : Nat} {v : BitVec 64}
    (found : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf
      m f a = some v) :
    v ≠ 0 ∧ ∃ g, g < st.mach.functions.val.length ∧
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog.funcAt v =
        some g ∧ m = (D g).lf.ssa.mod_atom.val ∧
      lowered.exports m f a = .function (baseOf (lowOf st) (D g).lf.ssa) ∧
      (D g).lf.ssa.param_types.val.length = a ∧ ∀ ty ∈ (D g).lf.ssa.param_types.val, ty = .Term := by
  rw [exportOf_inst enc driver, Option.map_eq_some_iff] at found
  obtain ⟨e, he, rfl⟩ := found
  obtain ⟨nz, ⟨r1, r2, r3, id⟩, hfind, lt, cf, hcf, hx⟩ := entry_row hfin he
  have lt : id.val < st.mach.functions.val.length := lt
  have hcf : out0.funcs.val[id.val]? = some cf := hcf
  obtain ⟨lowEx, exs⟩ := exports_low cs
  have ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st) := cs.functionIds
  have hlf := (A.acc id.val lt).lf
  have row : (lowOf st).functions.val[id.val]? = some (D id.val).lf.ssa := by
    rw [hp_lowOf, List.getElem?_map, hlf]
    rfl
  have idv : (D id.val).lf.ssa.id = id := UScalar.eq_of_val_eq (ids _ _ row)
  have sel : (programLink (funIndex := none) (lowOf st)).exportId m f a = some id := by
    rw [exportId_eq_find, exs, hfind]
    rfl
  have callee := (baseOf_spec ids row).1
  rw [idv] at callee
  -- the row's arity is the entry block's parameter count
  have key := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at key
  obtain ⟨b0, hb0, plen, terms⟩ := params_low cs hlf
  have lowIds : ∀ (g : Nat) (lf : BeamcCore.Mach.lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.id.val = g := by
    intro g lf hg
    refine ids g lf.ssa ?_
    rw [hp_lowOf, List.getElem?_map, hg]
    rfl
  have ar := CutExportArity.export_arity_of_cut h rfl lowIds (r1, r2, r3, id)
    (by rw [lowEx]; exact List.mem_of_find?_eq_some hfind) id.val _ b0 hlf idv hb0
  have ar : r3.val = b0.params.val.length := ar
  refine ⟨?_, id.val, lt, ?_, (export_mod cs sel hlf).symm, (exports_lowOf cs built names m f a id _ _ sel callee).1,
    by rw [plen, ← ar]; exact key.2, terms⟩
  · -- the address is `x`, which fits
    intro z
    have z1 := congrArg BitVec.toNat z
    have fits : e < 2 ^ 64 := by
      rw [← hx]
      scalar_tac
    simp only [BitVec.toNat_ofNat] at z1
    rw [Nat.mod_eq_of_lt fits] at z1
    exact nz (by simpa using z1)
  · refine enc.progOf.funcAt _ _ ?_
    obtain ⟨-, -, -, -, -, -, -, hfu, -⟩ := driver
    rw [hfu]
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hcf, hx]

/-- **A name that is not in the export table**, and is not BIF first, is undefined in the lowered program. -/
theorem missing_inst (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (driver : DriverAgrees obj (Image.ofProgram out0))
    (built : programExt (lowOf st) (linkExternal link) ft = some lowered) (exact_ : BifFirstExactN link link.names)
    {m f a : Nat} (notFirst : ¬ BifFirstN link.names m f a)
    (none_ : (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf
      m f a = none) :
    lowered.exports m f a = .undefined := by
  rw [exportOf_inst enc driver, Option.map_eq_none_iff] at none_
  have hsel : (programLink (funIndex := none) (lowOf st)).exportId m f a = none := by
    rw [exportId_eq_find, (exports_low cs).2, Option.map_eq_none_iff]
    cases hfind : st.mach.exports.val.find? (fun e => e.1.val == m && e.2.1.val == f && e.2.2.1.val == a) with
    | none => rfl
    | some r =>
      exfalso
      have key := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at key
      have im := (finish_checked_exports ends eR e1 st.mach .LinuxX86_64 true out0 hfin).1 r
        (List.mem_of_find?_eq_some hfind)
      rw [key.1.1, key.1.2, key.2, none_] at im
      cases im
  rw [programExt_exports_of_none built hsel]
  exact linkExternal_undefined (not_builtin_of_not_bifFirstN exact_ notFirst)

/-- **`ApplyLink` at a finished encoding of a certified run** (TAIL-APPLY-RUN), under the loader's names. -/
theorem applyLink_inst [CertMode mode] (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (driver : DriverAgrees obj (Image.ofProgram out0)) {runtime : Runtime World}
    (built : programExt (lowOf st) (linkExternal link) ft = some lowered) (loads : link.names = obj.atoms)
    (bifTable : BifFirstExactN link link.names) (interned : RuntimeAtomsAgree link.names runtime)
    {certs : Slice certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)}
    {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}
    (h : certcheck_mach.path_check.check_program_cut st.low .LinuxX86_64 st.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (A : ProgData st.low st.mach certs sigs
      (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
        runtime lowered st addrOf) (lowOf st) ft D W)
    (U : UlensOk (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog
      rd.ulens) :
    ApplyLink (wprog (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
        addrOf) runtime lowered st addrOf) (lowOf st) ft st.mach.functions.val.length D W rd)
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf := by
  -- the loader's names are the selected program's, so the lowered program's
  have names := atomsOf_layout enc.layout enc.agrees enc.atoms loads
  have eqs := atomsEq_of_compileSpec cs CertMode.certified
  have lowNames : (alloc.vec.Vec.deref (lowOf st).atom_table).val = link.names := by
    have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e0, names]
    exact (eqs.1.trans eqs.2.1).symm
  have found := fun {m f a : Nat} {v : BitVec 64} => function_inst (m := m) (f := f) (a := a) (v := v) cs enc hfin
    driver built ((RuntimeAtomsAgree.names interned).trans lowNames.symm) h A
  refine ⟨fun m f a v hv => (found hv).1, fun m f a v _ hv => ?_, fun m f a _ hn notFirst => ?_,
    fun g hg ci j cl hC n hop => ?_⟩
  · obtain ⟨-, g, lt, at_, hm, hx, len, terms⟩ := found hv
    exact ⟨g, lt, at_, hm, hx, len, terms⟩
  · refine missing_inst cs enc hfin driver built bifTable ?_ hn
    rw [names]
    exact notFirst
  · obtain ⟨ops, pcs, h1, h2, h3, h4, h5, h6⟩ :=
      apply_code (rd := rd) (progStruct_of_cut h) (linkedX86_inst enc runtime lowered) A hg hC hop
    exact ⟨ops, pcs, U g ops _ h2 h3.1 h1, h2, h3, h4, h5, h6⟩

end

end BeamcProofs.Top.ApplyLinkOf
